#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

#include "visits_search.hpp"

using namespace std;

using visits_search::KVisitsSolver;
using visits_search::density;
using visits_search::print_vec;
using visits_search::min_last_deadline;

// The nine-task sweep uses fixed-size scratch arrays in both heuristics.
bool edf_heuristic(int k, const vector<int>& d) {
    int n = (int)d.size(), L = k * n;
    int vis[16] = {0}, lst[16] = {0};
    for (int day = 1; day <= L; ++day) {
        int best = -1, best_due = 1e9;
        for (int i = 0; i < n; ++i) {
            if (vis[i] == k) continue;
            int due = (vis[i] == 0) ? d[i] : lst[i] + d[i];
            if (due < day) return false;
            if (due < best_due || (due == best_due && d[i] < d[best])) {
                best_due = due; best = i;
            }
        }
        vis[best]++; lst[best] = day;
    }
    return true;
}

bool clock_heuristic(int k, const vector<int>& deadlines) {
    int n = (int)deadlines.size();
    vector<pair<int, int>> groups;
    for (int x : deadlines) {
        if (!groups.empty() && groups.back().first == x) groups.back().second++;
        else groups.push_back({x, 1});
    }
    struct Ev { double t; int g; int idx_in_g; };
    vector<Ev> evs;
    evs.reserve(k * n);
    for (int g = 0; g < (int)groups.size(); ++g) {
        int dj = groups[g].first, mj = groups[g].second;
        for (int h = 1; h <= k * mj; ++h)
            evs.push_back({(double)h * dj / mj, g, (h - 1) % mj});
    }
    sort(evs.begin(), evs.end(), [](const Ev& a, const Ev& b) {
        if (abs(a.t - b.t) > 1e-12) return a.t < b.t;
        return a.g < b.g;
    });
    int base[16] = {0}, last[16] = {0};
    for (size_t g = 1; g < groups.size(); ++g) base[g] = base[g - 1] + groups[g - 1].second;
    for (int day = 1; day <= k * n; ++day) {
        int job = base[evs[day - 1].g] + evs[day - 1].idx_in_g;
        int dj = groups[evs[day - 1].g].first;
        if (last[job] == 0) { if (day > dj) return false; }
        else { if (day - last[job] > dj) return false; }
        last[job] = day;
    }
    return true;
}

int main() {
    KVisitsSolver solver;
    int k = 3, target_n = 9;
    int max_d = k * (target_n - 1);
    long long checked = 0, fast_pass = 0, unsat = 0, timeouts = 0;
    vector<int> cur(target_n);

    auto rec = [&](auto&& self, int idx, int start_d, __int128 num, __int128 den) -> void {
        if (idx == target_n - 1) {
            long long dn = min_last_deadline(num, den, start_d);
            if (dn < 0 || dn > max_d) return;
            cur[target_n - 1] = (int)dn;
            checked++;
            if (edf_heuristic(k, cur) || clock_heuristic(k, cur)) {
                fast_pass++;
                return;
            }
            int res = solver.solve(k, cur, 500000);
            if (res == 0) {
                unsat++;
                if (unsat <= 20) {
                    cout << "  UNSAT k=3 n=9 d="; print_vec(cur);
                    cout << " rho=" << density(cur) << "\n" << flush;
                }
            } else if (res == -1) {
                timeouts++;
                if (timeouts <= 10) {
                    cout << "  TIMEOUT k=3 n=9 d="; print_vec(cur);
                    cout << " rho=" << density(cur) << "\n" << flush;
                }
            }
            return;
        }
        for (int dv = start_d; dv <= max_d; ++dv) {
            __int128 g = std::gcd((long long)den, (long long)dv);
            __int128 nnum = num * (dv / g) + (den / g);
            __int128 nden = den * (dv / g);
            if (nnum >= nden) continue;
            if (nnum * max_d + (__int128)(target_n - 1 - idx) * nden > nden * max_d) continue;
            __int128 g2 = std::gcd((long long)nnum, (long long)nden);
            if (g2 > 1) { nnum /= g2; nden /= g2; }
            cur[idx] = dv;
            self(self, idx + 1, dv, nnum, nden);
        }
    };

    rec(rec, 0, 2, 0, 1);
    cout << "Exhaustive k=3 n=9: checked=" << checked << ", fast_pass=" << fast_pass
         << ", unsat=" << unsat << ", timeouts=" << timeouts << "\n" << flush;
    return 0;
}
