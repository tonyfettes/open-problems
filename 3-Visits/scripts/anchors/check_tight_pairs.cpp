// Tight-pair search for finite pinwheel scheduling with three visits.
// Build with c++ -O3 -std=c++17.  No floating-point decisions or timeouts.
// Usage: ./pairs beta|unit MIN_N MAX_N
//        ./pairs word d1 d2 ...   (try one sorted vector)
// The frontier enumerator checks the *minimal vectors*. Tight-pair success
// need not be monotone. A word it gives is monotone in ordinary deadlines.

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>

namespace {
using U = unsigned __int128;
using Count = std::uint64_t;
constexpr int MaxN = 20;
constexpr int MaxD = 3 * MaxN - 3;

void require(bool ok, const char *reason) {
    if (!ok) throw std::runtime_error(reason);
}

struct Search {
    int n, cap, d[MaxN]{}, p[MaxN]{};
    U unit = 1, budget = 0, weight[MaxD + 1]{};
    Count profiles = 0, misses = 0;
    bool beta;

    Search(int count, bool fixed) : n(count), cap(3 * n - 3), beta(fixed) {
        require(2 <= n && n <= MaxN, "task count out of range");
        for (int i = 1; i <= cap; ++i)
            unit *= i / std::gcd(i, int(unit % i));
        // beta_2 = 4/3. For larger n the denominator n^3-n need
        // not divide the lcm, so scale every weight by it too.
        const int den = n == 2 ? 3 : n * n * n - n;
        if (beta) unit *= den;
        budget = unit + (beta ? (n == 2 ? 1 : 2) * (unit / den) : 0);
        for (int i = 1; i <= cap; ++i) weight[i] = unit / i;
    }

    void show(const char *what) const {
        std::cout << what;
        for (int i = 0; i < n; ++i) std::cout << " " << d[i];
        std::cout << std::endl;
    }

    // Select two exact-distance dates p and p+d. Check the demands of
    // the remaining visits against the sorted unreserved days.
    bool find(int i, U used) {
        if (i == n) {
            int mass[3 * MaxN + 1]{};
            for (int j = 0; j < n; ++j) {
                const int due = p[j] + 2 * d[j];
                if (due <= 3 * n) ++mass[due];
            }
            for (int t = 1, balance = 0; t <= 3 * n; ++t) {
                balance += mass[t] - int(!(used & (U(1) << t)));
                if (balance > 0) return false;
            }
            return true;
        }
        const int h = d[i];
        const int upper = i && h == d[i - 1] ? p[i - 1] - 1 : h;
        // Equal classes are tried in decreasing phase order.
        auto choices = std::uint64_t(~(used | (used >> h))) &
                       ((std::uint64_t(1) << (upper + 1)) - 2);
        while (choices) {
            const int x = 63 - __builtin_clzll(choices);
            choices ^= std::uint64_t(1) << x;
            p[i] = x;
            if (find(i + 1, used | (U(1) << x) | (U(1) << (x + h)))) return true;
        }
        return false;
    }

    // Independently construct a physical word, skip idle days and verify
    // all counts and gaps. No bit mask or prefix overloads in this pass.
    void replay(bool print = false) const {
        int at[2 * MaxD + 3 * MaxN + 1]{}, order[MaxN], last[MaxN]{}, hits[MaxN]{};
        for (int i = 0; i < n; ++i) {
            require(1 <= p[i] && p[i] <= d[i], "bad phase");
            for (int t : {p[i], p[i] + d[i]}) {
                require(!at[t], "pair collision");
                at[t] = i + 1;
            }
            order[i] = i;
        }
        std::sort(order, order + n, [&](int i, int j) {
            return p[i] + 2 * d[i] < p[j] + 2 * d[j];
        });
        int day = 1;
        for (int j = 0; j < n; ++j) {
            int i = order[j];
            while (at[day]) ++day;
            require(day <= p[i] + 2 * d[i], "third visit late");
            at[day++] = i + 1;
        }
        int length = 0;
        if (print) {
            std::cout << "phases";
            for (int j = 0; j < n; ++j) std::cout << " " << p[j];
            std::cout << "\nword";
        }
        for (int t = 1; t <= std::max(2 * d[n - 1], day - 1); ++t) {
            if (!at[t]) continue;
            int i = at[t] - 1;
            if (print) std::cout << " " << i;
            ++length;
            require(length - last[i] <= d[i], "bad actual gap");
            last[i] = length;
            ++hits[i];
        }
        for (int j = 0; j < n; ++j) require(hits[j] == 3, "bad quota");
        if (print) std::cout << "\n";
    }

    bool endpoint() const {
        if (n == 2) return d[0] == 1 && d[1] == 3;
        if (d[0] != n - 1 || d[n - 1] != n + 1) return false;
        for (int i = 1; i < n - 1; ++i)
            if (d[i] != n) return false;
        return true;
    }

    // d[0..i) is fixed. Rem is the unspent reciprocal budget.
    // At the final rank use the least sorted choice. Decreasing a
    // largest entry has the smallest positive reciprocal increment.
    void enumerate(int i, int low, U rem) {
        const int r = n - i;
        if (rem < r * weight[cap]) return;
        if (r == 1) {
            const int h = std::max(low, int((unit + rem - 1) / rem));
            if (h > cap || h == 1 || rem >= weight[h - 1]) return;
            d[i] = h;
            ++profiles;
            if (find(0, 0)) {
                replay();
            } else {
                ++misses;
                show("no exact-distance pairs with prefix completion");
                require(beta && endpoint(), "non-endpoint miss; test unrestricted scheduling");
            }
            return;
        }
        const int hi = i ? cap : n - 1; // ordinary round robin above this
        for (int h = low; h <= hi; ++h) {
            if (weight[h] + (r - 1) * weight[cap] > rem) continue;
            // A suffix with all entries >= h would still be legal
            // after decreasing one h. It cannot be minimal.
            if (h > 1 && (r - 1) * weight[h] + weight[h - 1] <= rem) break;
            d[i] = h;
            enumerate(i + 1, h, rem - weight[h]);
        }
    }
};
} // namespace

int main(int argc, char **argv) {
    require(argc >= 4, "use beta|unit MIN_N MAX_N, or word d1 d2 ...");
    const std::string mode = argv[1];
    if (mode == "word") {
        Search s(argc - 2, false);
        for (int i = 0; i < s.n; ++i) {
            s.d[i] = std::stoi(argv[i + 2]);
            require(1 <= s.d[i] && s.d[i] <= MaxD, "deadline out of range");
        }
        require(std::is_sorted(s.d, s.d + s.n), "sort deadlines first");
        if (s.find(0, 0)) s.replay(true);
        else std::cout << "no tight-pair certificate\n";
        return 0;
    }
    require((mode == "unit" || mode == "beta") && argc == 4, "invalid mode");
    const int first = std::stoi(argv[2]), last = std::stoi(argv[3]);
    require(2 <= first && first <= last && last <= MaxN, "invalid range");
    for (int n = first; n <= last; ++n) {
        Search s(n, mode == "beta");
        s.enumerate(0, 1, s.budget);
        require(s.misses == (s.beta ? 1 : 0), "unexpected number of misses");
        std::cout << mode << " n=" << n << " profiles=" << s.profiles
                  << " misses=" << s.misses << std::endl;
    }
}
