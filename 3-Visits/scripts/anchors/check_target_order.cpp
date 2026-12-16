// Rank visits by three equally spaced targets per task.
// Build with c++ -std=c++17 -O3. No solver, time limit or floating-point tests.
// Usage: ./order all|frontier MAX_N [weak|strict]
//        ./order word weak|strict d1 d2 ...
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>

namespace {
constexpr int max_n = 16;
constexpr int max_deadline = 3 * max_n - 3;
using Int = std::int64_t;
using Bounds = std::array<std::array<int, max_n + 1>, max_n + 1>;

void require(bool condition, const char *message) {
    if (!condition) throw std::runtime_error(message);
}

struct Search {
    int n, scale, step;
    int d[max_n]{}, lo[max_n]{}, hi[max_n]{};
    int word[3 * max_n]{}, last[max_n]{}, count[max_n]{};
    Bounds bounds[3 * max_n + 1];
    Int nodes = 0;

    Search(int size, bool strict) : n(size), scale(strict ? n + 1 : 1), step(strict) {
        require(1 <= n && n <= max_n, "bad size");
    }

    // bounds[z][i][j] is the longest path lower bound on x[j]-x[i]
    // after z events. The extra vertex n is the fixed origin.
    bool solve(int min_start = -max_deadline) {
        std::fill(last, last + n, 0);
        std::fill(count, count + n, 0);
        for (int i = 0; i < n; ++i) {
            require(1 <= d[i] && d[i] <= max_deadline, "bad deadline");
            require(!i || d[i-1] <= d[i], "unsorted deadlines");
            lo[i] = scale * std::max(1 - d[i], min_start);
            hi[i] = scale * d[i];
            if (lo[i] > hi[i]) return false;
        }
        for (int i = 0; i <= n; ++i)
            for (int j = 0; j <= n; ++j)
                bounds[0][i][j] = i == j ? 0 :
                    (j == n ? 0 : lo[j]) - (i == n ? 0 : hi[i]);
        if (!visit(0)) return false;
        audit();
        return true;
    }

    bool visit(int z) {
        if (z == 3 * n) return true;
        ++nodes;
        const int prev = z ? word[z-1] : n;
        const int offset = z ? (count[prev] - 1) * d[prev] : 0;
        const auto &g = bounds[z];
        int due[3 * max_n + 1]{};
        std::pair<int, int> choices[max_n];
        int len = 0;
        for (int j = 0; j < n; ++j) {
            if (count[j] == 3) continue;
            // The next target of j cannot precede the last one chosen.
            if (z && g[j][prev] + scale * (offset - count[j] * d[j]) + step > 0)
                return false;
            int first = last[j] + d[j];
            if (first <= z) return false;
            // Equal-deadline labels have the same target order at every level.
            if (j == 0 || d[j-1] < d[j] || count[j-1] > count[j])
                choices[len++] = {first, j};
            for (int r = count[j], t = first; r < 3 && t <= 3 * n; ++r, t += d[j])
                ++due[t];
        }
        int load = 0;
        for (int t = z + 1; t <= 3 * n; ++t) {
            load += due[t];
            if (load > t - z) return false;
        }
        std::sort(choices, choices + len);
        for (int k = 0; k < len; ++k) {
            auto [first, j] = choices[k];
            if (first > z+1 && choices[0].first == z+1) break;
            const int edge = z ? scale * (offset - count[j] * d[j]) + step : lo[j];
            auto &h = bounds[z+1];
            for (int a = 0; a <= n; ++a)
                for (int b = 0; b <= n; ++b)
                    h[a][b] = std::max(g[a][b], g[a][prev] + edge + g[j][b]);
            int old = last[j];
            word[z] = j;
            ++count[j];
            last[j] = z + 1;
            if (visit(z + 1)) return true;
            --count[j];
            last[j] = old;
        }
        return false;
    }

    // Independently replay all sorted targets and physical waits.
    void audit() const {
        int seen[max_n]{}, day[max_n]{}, previous = 0;
        const auto &x = bounds[3*n][n];
        for (int t = 1; t <= 3*n; ++t) {
            const int j = word[t-1];
            require(0 <= j && j < n, "bad label");
            require(lo[j] <= x[j] && x[j] <= hi[j], "bad start");
            require(t - day[j] <= d[j], "bad wait");
            day[j] = t;
            const int target = x[j] + scale * seen[j]++ * d[j];
            require(t == 1 || previous + step <= target, "bad order");
            previous = target;
        }
        for (int j = 0; j < n; ++j) require(seen[j] == 3, "bad count");
    }

    void print() const {
        std::cout << "start numerators";
        for (int j = 0; j < n; ++j) std::cout << ' ' << bounds[3*n][n][j];
        std::cout << " denominator " << scale << "\nword";
        for (int t = 0; t < 3*n; ++t) std::cout << ' ' << word[t]+1;
        std::cout << '\n';
    }
};

struct Enumeration {
    Search search;
    bool frontier;
    int cap;
    Int unit = 1, weight[max_deadline+1]{}, cases = 0;

    Enumeration(int n, bool minimal, bool strict)
        : search(n, strict), frontier(minimal), cap(3*n - 3) {
        // lcm(1,...,45) < 10^19. Restrict enumeration to n <= 14
        // for ample headroom in the signed products below.
        require(2 <= n && n <= 14, "bad enumeration size");
        for (int v = 1; v <= cap; ++v) unit = std::lcm(unit, Int(v));
        for (int v = 1; v <= cap; ++v) weight[v] = unit / v;
    }

    void generate(int i, int low, Int remaining) {
        int left = search.n - i;
        for (int v = low; v <= cap; ++v) {
            if (weight[v] + (left-1)*weight[cap] > remaining) continue;
            if (frontier && weight[v-1] + (left-1)*weight[v] <= remaining) break;
            search.d[i] = v;
            if (left > 1) {
                generate(i+1, v, remaining - weight[v]);
                continue;
            }
            if (frontier) {
                // This leaf must actually be componentwise minimal.
                Int room = remaining - weight[v];
                for (int j = 0; j <= i; ++j) {
                    int x = search.d[j];
                    if (weight[x-1] - weight[x] <= room) {
                        room = -1;
                        break;
                    }
                }
                if (room < 0) continue;
            }
            ++cases;
            if (!search.solve()) {
                std::cout << "failed";
                for (int j = 0; j <= i; ++j) std::cout << ' ' << search.d[j];
                std::cout << std::endl;
                throw std::runtime_error("no target order");
            }
        }
    }
};

bool strict_mode(const std::string &s) {
    require(s == "weak" || s == "strict", "use weak or strict");
    return s == "strict";
}

void boundary() {
    for (int n = 4; n <= max_n; ++n) {
        Search s(n, false);
        std::fill(s.d, s.d+n, n);
        s.d[0] = n-1;
        s.d[n-1] = n+2;
        require(s.solve(4-n), "missing sharp order");
        require(!s.solve(5-n), "unexpected stronger order");
    }
}
} // namespace

int main(int argc, char **argv) {
    try {
        require(argc >= 3, "use all, frontier or word");
        std::string command = argv[1];
        if (command == "word") {
            Search s(argc-3, strict_mode(argv[2]));
            for (int i = 0; i < s.n; ++i) s.d[i] = std::stoi(argv[i+3]);
            if (!s.solve()) {
                std::cout << "no target order\n";
                return 1;
            }
            s.print();
            return 0;
        }
        require(command == "all" || command == "frontier", "invalid mode");
        require(argc <= 4, "too many arguments");
        bool strict = argc == 4 && strict_mode(argv[3]);
        int upper = std::stoi(argv[2]);
        require(upper >= 2 && upper <= 14, "enumerate 2 to 14 tasks");
        boundary();
        for (int n = 2; n <= upper; ++n) {
            Enumeration e(n, command == "frontier", strict);
            e.generate(0, 2, e.unit);
            std::cout << "n " << n << " cases " << e.cases
                      << " nodes " << e.search.nodes << std::endl;
        }
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
