// Check the two window inequalities and the greedy rule against exact partitions.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Dates = std::uint32_t;

Dates day(int t) { return Dates{1} << (t - 1); }

bool window_test(Dates dates, int d) {
    const int size = std::popcount(dates);
    const Dates window = (Dates{1} << d) - 1;
    auto count = [&](int start) { return std::popcount((dates >> start) & window); };
    int least_last = size;
    for (int j = 0; j <= d; ++j) {
        least_last = std::min(least_last, count(d + j));
        if (count(0) + 2 * count(j) < size || count(0) + count(j) + least_last < size)
            return false;
    }
    return true;
}

int main() {
    int cases = 0, feasible = 0;
    for (int d = 1; d <= 7; ++d) {
        const int horizon = 3 * d;
        std::vector<std::vector<Dates>> triples(horizon + 1);
        for (int t = 3; t <= horizon; ++t)
            for (int b = t - 1; b >= std::max(2, t - d); --b)
                for (int a = std::min(d, b - 1); a >= std::max(1, b - d); --a)
                    triples[t].push_back(day(a) | day(b) | day(t));

        std::vector<bool> exact(Dates{1} << horizon), greedy(exact.size());
        exact[0] = greedy[0] = true;
        for (Dates dates = 0; dates < exact.size(); ++dates) {
            if (std::popcount(dates) % 3 != 0) continue;
            if (dates != 0) {
                bool first = true;
                for (Dates triple : triples[std::bit_width(dates)]) {
                    if ((dates & triple) != triple) continue;
                    if (first) {
                        greedy[dates] = greedy[dates ^ triple];
                        first = false;
                    }
                    if (exact[dates ^ triple]) {
                        exact[dates] = true;
                        break;
                    }
                }
            }
            if (greedy[dates] != exact[dates] || window_test(dates, d) != exact[dates]) {
                std::cerr << "Mismatch for deadline " << d << " and date mask " << dates << '\n';
                return 1;
            }
            ++cases;
            feasible += exact[dates];
        }
    }
    std::cout << cases << " cases, " << feasible << " feasible\n";
}
