// Check window packing ranks, exact partitions, and weak triples.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Dates = std::uint32_t;

Dates day(int t) { return Dates{1} << (t - 1); }

template <class WindowCount>
int window_rank(int size, int d, WindowCount count) {
    int bound = size;
    int least_last = size;
    for (int j = 0; j <= d; ++j) {
        least_last = std::min(least_last, count(d + j));
        bound = std::min({bound, count(0) + 2 * count(j), count(0) + count(j) + least_last});
    }
    return bound / 3;
}

int main() {
    int cases = 0, feasible = 0, sets = 0, weak = 0;
    for (int d = 1; d <= 7; ++d) {
        const int horizon = 3 * d;
        const Dates window = (Dates{1} << d) - 1;
        std::vector<std::vector<Dates>> triples(horizon + 1);
        for (int t = 3; t <= horizon; ++t)
            for (int b = t - 1; b >= std::max(2, t - d); --b)
                for (int a = std::min(d, b - 1); a >= std::max(1, b - d); --a)
                    triples[t].push_back(day(a) | day(b) | day(t));

        for (int a = 1; a <= d; ++a)
            for (int b = a; b <= a + d; ++b)
                for (int c = b; c <= b + d; ++c) {
                    auto count = [&](int start) {
                        int total = 0;
                        for (int t : {a, b, c}) total += start < t && t <= start + d;
                        return total;
                    };
                    if (window_rank(3, d, count) != 1) {
                        std::cerr << "Weak triple mismatch at " << d << ": "
                                  << a << ' ' << b << ' ' << c << '\n';
                        return 1;
                    }
                    ++weak;
                }

        std::vector<int> rank(Dates{1} << horizon);
        std::vector<bool> greedy(rank.size());
        greedy[0] = true;
        for (Dates dates = 0; dates < rank.size(); ++dates) {
            if (dates != 0) {
                const int last = std::bit_width(dates);
                rank[dates] = rank[dates ^ day(last)];
                bool first = true;
                for (Dates triple : triples[last]) {
                    if ((dates & triple) != triple) continue;
                    rank[dates] = std::max(rank[dates], 1 + rank[dates ^ triple]);
                    if (first) {
                        greedy[dates] = greedy[dates ^ triple];
                        first = false;
                    }
                }
            }
            const int size = std::popcount(dates);
            const bool partition = rank[dates] * 3 == size;
            auto count = [&](int start) { return std::popcount((dates >> start) & window); };
            if (window_rank(size, d, count) != rank[dates] || greedy[dates] != partition) {
                std::cerr << "Mismatch for deadline " << d << " and date mask " << dates << '\n';
                return 1;
            }
            ++sets;
            if (size % 3 == 0) {
                ++cases;
                feasible += partition;
            }
        }
    }
    std::cout << cases << " cases, " << feasible << " feasible\n";
    std::cout << sets << " packing ranks and " << weak << " weak triples verified\n";
}
