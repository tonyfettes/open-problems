// Find exact pairs while every longest task keeps one column.
// All successful witnesses are replayed as calendars before acceptance.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>

namespace {
using U = std::uint64_t;
using Cost = std::int64_t;
constexpr int Limit = 26;
constexpr U bit(int i) { return U(1) << i; }

void require(bool ok, const char *message) {
    if (!ok) throw std::runtime_error(message);
}

struct Search {
    int D, n = 0, m = 0;
    int d[Limit]{}, p[Limit]{}, equal[Limit]{};
    Cost unit = 1, w[Limit+1]{};
    U full, columns = 0;
    U tested = 0, steps = 0;
    bool minimal;

    Search(int period, bool boundary) : D(period), full(bit(D)-1), minimal(boundary) {
        for (int j=1; j<=D; ++j) unit = std::lcm(unit, Cost(j));
        for (int j=1; j<=D; ++j) w[j] = unit*D/j;
    }

    bool finish(U jobs, U cols, int spare) {
        // Among column sets containing the pairs, the earliest available
        // extra columns maximize the number of open dates at every horizon.
        for (; spare>0; --spare) cols |= (cols+1) & ~cols;
        int due[3*Limit+1]{};
        for (int j=0; j<n; ++j) ++due[p[j]+2*d[j]+1];
        int room = 0;
        for (int j=0; j<3*D; ++j) {
            if ((cols & bit(j%D)) && (j>=2*D || !(jobs & bit(j)))) ++room;
            if ((room -= due[j+1]) < 0) return false;
        }
        columns = cols;
        return true;
    }

    bool find(int i, U jobs, U cols) {
        ++steps;
        int spare = m-__builtin_popcountll(cols);
        if (spare<0) return false;
        if (i==n) return finish(jobs, cols, spare);

        // Every remaining label still needs a distinct row-one position.
        if (__builtin_popcountll(jobs & full) + n-i > m) return false;
        const int x = d[i];
        const int u = i && d[i-1]==x ? p[i-1] : x;
        U ways = ~(jobs | (jobs >> x)) & (bit(u)-1);
        U back = (cols | (cols<<D)) >> x;
        if (!spare) ways &= cols & back;
        if (spare==1) ways &= cols | back;
        if (__builtin_popcountll(ways) < equal[i]) return false;
        // Try extensions of an existing set of columns before new ones.
        U first = ways & (cols | back);
        U rest = ways ^ first;
        for (U options : {first, rest}) {
            while (options) {
                const int j = 63-__builtin_clzll(options);
                options ^= bit(j);
                p[i] = j;
                U add = bit(j) | bit(j+x);
                if (find(i+1, jobs | add, cols | (add & full) | (add >> D))) return true;
            }
        }
        return false;
    }

    void replay() const {
        // Use actual dates, including those of all the period-D labels.
        // This pass needs only the phases and column set found above.
        int calendar[3*Limit+1]{}, order[Limit]{};
        auto place = [&](int date, int label) {
            require(date>=1 && date<=3*D && !calendar[date], "occupied or invalid date");
            calendar[date] = label+1;
        };
        int count = n;
        for (int c=1; c<=D; ++c) {
            if (columns & bit(c-1)) continue;
            for (int r=0; r<3; ++r) place(c+r*D, count);
            ++count;
        }
        require(count==n+D-m, "wrong number of stationary labels");
        for (int i=0; i<n; ++i) {
            require(0<=p[i] && p[i]<d[i], "invalid phase");
            place(p[i]+1, i);
            place(p[i]+1+d[i], i);
            order[i] = i;
        }
        std::sort(order, order+n, [&](int i, int j) {
            return p[i]+2*d[i] < p[j]+2*d[j];
        });
        int day = 1;
        for (int j=0; j<n; ++j) {
            while (day<=3*D && calendar[day]) ++day;
            int i = order[j];
            require(day<=p[i]+1+2*d[i], "missed extra visit");
            place(day, i);
        }
        int last[Limit]{}, hits[Limit]{};
        for (int t=1; t<=3*D; ++t) {
            if (!calendar[t]) continue;
            int j = calendar[t]-1;
            require(t-last[j]<=(j<n ? d[j] : D), "late visit");
            ++hits[j];
            last[j] = t;
        }
        for (int i=0; i<count; ++i) require(hits[i]==3, "incorrect multiplicity");
    }

    void enumerate(int i, int low, Cost sum) {
        if (sum+(n-i)*w[D-1] > unit*(D-1)) return;
        if (i<n) {
            for (int j=low; j<D; ++j) {
                d[i] = j;
                enumerate(i+1, j, sum+w[j]);
            }
            return;
        }
        m = int((sum+unit-1)/unit);
        require(n>=1 && n==i, "incomplete nonempty profile");
        const int a = d[n-1];
        if (minimal && sum+w[a-1]-w[a]<=unit*m) return;
        for (int j=n-1; j>=0; --j)
            equal[j] = j+1<n && d[j]==d[j+1] ? equal[j+1]+1 : 1;
        ++tested;
        if (!find(0, 0, 0)) {
            std::cerr << "no pair certificate D=" << D << " m=" << m;
            for (int j=0; j<n; ++j) std::cerr << " " << d[j];
            std::cerr << '\n';
            throw std::runtime_error("restriction failed");
        }
        replay();
    }

    void run() {
        for (n=1; n<=D-2; ++n) enumerate(0, 2, 0);
        std::cout << D << " profiles " << tested << " search nodes " << steps << std::endl;
    }
};
} // namespace

int main(int argc, char **argv) {
    require(argc==4, "usage: columns all|boundary LOW HIGH");
    std::string mode(argv[1]);
    int low=std::stoi(argv[2]), high=std::stoi(argv[3]);
    require(mode=="all" || mode=="boundary", "unknown mode");
    require(3<=low && low<=high && high<=Limit, "period out of range");
    for (int D=low; D<=high; ++D) Search(D, mode=="boundary").run();
}
