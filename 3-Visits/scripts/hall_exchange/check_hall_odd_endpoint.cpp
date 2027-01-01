// Independent check of Section 7 of hall_odd_saturation.md.
// Enumerate triples directly. Keep full rows labeled during iterative deepening.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>

namespace {
int a, deficient;
std::vector<int> need, candidates, rows;
std::array<int, 7> counts;

int day(int i) { return 1 << (i - 1); }

bool fits(int index, int triple) {
    return need[triple] <= (index == a - 2 ? 2 * a - 1 : a);
}

bool repair(int left, int hole) {
    if (need[hole | deficient] <= a) return true;
    if (left == 0) return false;
    for (int i = 0; i < a - 1; ++i) {
        for (int w = rows[i]; w; w &= w - 1) {
            int v = w & -w;
            if (!fits(i, rows[i] ^ hole ^ v)) continue;
            rows[i] ^= hole ^ v;
            bool found = repair(left - 1, v);
            rows[i] ^= hole ^ v;
            if (found) return true;
        }
    }
    // A full swap cannot change whether the current hole completes X.
    if (left == 1) return false;
    for (int i = 0; i < a - 1; ++i) {
        for (int j = i + 1; j < a - 1; ++j) {
            for (int s = rows[i]; s; s &= s - 1) {
                for (int v = rows[j]; v; v &= v - 1) {
                    int mask = (s & -s) | (v & -v);
                    if (!fits(i, rows[i] ^ mask) || !fits(j, rows[j] ^ mask)) continue;
                    rows[i] ^= mask;
                    rows[j] ^= mask;
                    bool found = repair(left - 1, hole);
                    rows[i] ^= mask;
                    rows[j] ^= mask;
                    if (found) return true;
                }
            }
        }
    }
    return false;
}

void enumerate(int start, int free_days) {
    if (static_cast<int>(rows.size()) == a - 2) {
        for (int w = free_days; w; w &= w - 1) {
            int h = w & -w;
            if (need[free_days ^ h] > 2 * a - 1) continue;
            rows.push_back(free_days ^ h);
            int k = 0;
            while (k <= 5 && !repair(k, h)) ++k;
            ++counts[k]; // Index 6 records a failure.
            rows.pop_back();
        }
        return;
    }
    for (int p = start; p < static_cast<int>(candidates.size()); ++p) {
        int mask = candidates[p];
        if ((mask & free_days) != mask) continue;
        rows.push_back(mask);
        enumerate(p + 1, free_days ^ mask);
        rows.pop_back();
    }
}

void run() {
    int t = 3 * a;
    int all = (1 << t) - 1;
    need.assign(1 << t, t + 1);
    counts.fill(0);
    std::vector<std::array<int, 4>> triples;
    for (int i = 1; i <= t; ++i)
        for (int j = i + 1; j <= t; ++j)
            for (int k = j + 1; k <= t; ++k) {
                int mask = day(i) | day(j) | day(k);
                need[mask] = std::max({i, j - i, k - j});
                if (need[mask] <= a) triples.push_back({i, j, k, mask});
            }

    for (int x = 1; x <= t; ++x) {
        for (int y = x + 1; y <= t; ++y) {
            deficient = day(x) | day(y);
            bool valid = false;
            for (int z = 1; z <= t; ++z)
                if (need[deficient | day(z)] <= a) valid = true;
            if (!valid) continue;
            if (y <= 2 * a && (x > a + 1 || y - x > a + 1)) continue;

            // Impose only alignment and removal of periodic rows before a.
            // The number of early triples is unrestricted in this enumeration.
            candidates.clear();
            for (auto [i, j, k, mask] : triples) {
                if (mask & deficient) continue;
                if (k > 2 * a) {
                    if (i != j - a && !(deficient & day(j - a))) continue;
                    if (k != j + a && !(deficient & day(j + a))) continue;
                    if (i == j - a && k == j + a && j != 2 * a) continue;
                }
                candidates.push_back(mask);
            }
            enumerate(0, all ^ deficient);
        }
    }
}
} // namespace

int main() {
    constexpr int totals[] = {39, 444, 2420, 5009, 4024, 966};
    for (a = 2; a <= 7; ++a) {
        run();
        std::cout << "a=" << a << "  distances 0..5";
        int total = 0;
        for (int k = 0; k <= 5; ++k) {
            std::cout << ' ' << counts[k];
            total += counts[k];
        }
        std::cout << "  failed=" << counts[6] << '\n';
        if (counts[6] || total != totals[a - 2]) return 1;
    }
}
