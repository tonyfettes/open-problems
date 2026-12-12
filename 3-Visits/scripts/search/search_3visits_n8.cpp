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
using visits_search::clock_heuristic;
using visits_search::edf_heuristic;

void run_exhaustive_n(int k, int target_n, long long limit = 500000) {
    KVisitsSolver solver;
    int max_d = k * (target_n - 1);
    long long checked = 0, fast_pass = 0, unsat = 0, timeouts = 0;
    double best_unsat_rho = 2.0;
    vector<int> best_unsat;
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
            int res = solver.solve(k, cur, limit);
            if (res == 0) {
                unsat++;
                double rho = density(cur);
                if (rho < best_unsat_rho - 1e-12) {
                    best_unsat_rho = rho;
                    best_unsat = cur;
                }
                if (unsat <= 10) {
                    cout << "  UNSAT k=" << k << " n=" << target_n << " d=";
                    print_vec(cur);
                    cout << " rho=" << rho << "\n" << flush;
                }
            } else if (res == -1) {
                timeouts++;
                if (timeouts <= 10) {
                    cout << "  TIMEOUT k=" << k << " n=" << target_n << " d=";
                    print_vec(cur);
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
    cout << "Exhaustive k=" << k << " n=" << target_n
         << ": checked=" << checked << ", fast_pass=" << fast_pass
         << ", unsat=" << unsat << ", timeouts=" << timeouts;
    if (!best_unsat.empty()) {
        cout << ", min_unsat_rho=" << best_unsat_rho << " at ";
        print_vec(best_unsat);
    }
    cout << "\n" << flush;
}

int main() {
    run_exhaustive_n(3, 8, 500000);
    return 0;
}
