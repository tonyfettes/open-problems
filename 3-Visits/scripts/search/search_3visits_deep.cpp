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

// This sweep also replays every witness against the sorted deadlines.
struct CheckedSolver : KVisitsSolver {
    int solve(int k_in, const vector<int>& deadlines, long long limit = 2000000) {
        int result = KVisitsSolver::solve(k_in, deadlines, limit);
        if (result != 1) return result;
        vector<int> cnt(n, 0), lst(n, 0);
        for (int t = 1; t <= L; ++t) {
            int j = sched[t - 1];
            assert(j >= 0 && j < n);
            if (cnt[j] == 0) assert(t <= d[j]);
            else assert(t - lst[j] <= d[j]);
            cnt[j]++;
            lst[j] = t;
        }
        for (int i = 0; i < n; ++i) assert(cnt[i] == k);
        return 1;
    }
};

void run_exhaustive_n(int k, int target_n, long long limit = 1000000) {
    CheckedSolver solver;
    int max_d = k * (target_n - 1);
    long long checked = 0, clock_pass = 0, unsat = 0, timeouts = 0;
    double best_unsat_rho = 2.0;
    vector<int> best_unsat;
    vector<int> cur(target_n);

    auto rec = [&](auto&& self, int idx, int start_d, __int128 num, __int128 den) -> void {
        if (idx == target_n - 1) {
            long long dn = min_last_deadline(num, den, start_d);
            if (dn < 0 || dn > max_d) return;
            cur[target_n - 1] = (int)dn;
            checked++;
            if (clock_heuristic(k, cur)) {
                clock_pass++;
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
                if (timeouts <= 5) {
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
         << ": checked=" << checked << ", clock_pass=" << clock_pass
         << ", unsat=" << unsat << ", timeouts=" << timeouts;
    if (!best_unsat.empty()) {
        cout << ", min_unsat_rho=" << best_unsat_rho << " at ";
        print_vec(best_unsat);
    }
    cout << "\n" << flush;
}

// Search all q=3 (three distinct deadlines a < b < c) with multiplicities (x, y, z)
// up to n <= max_n and rho <= 1
void run_q3_sweep(int k, int max_n, int max_a) {
    CheckedSolver solver;
    cout << "\n=== q=3 sweep for " << k << "-Visits (n <= " << max_n << ", a <= " << max_a << ", rho <= 1) ===\n";
    long long checked = 0, unsat = 0, timeouts = 0;
    double best_rho = 2.0;
    vector<int> best_inst;
    for (int n = 3; n <= max_n; ++n) {
        int max_c = k * (n - 1);
        for (int a = 2; a <= min(max_a, max_c - 2); ++a) {
            for (int x = 1; x < min(a, n - 1); ++x) {
                for (int b = a + 1; b <= max_c - 1; ++b) {
                    for (int y = 1; x + y < n; ++y) {
                        int z = n - x - y;
                        // x/a + y/b < 1
                        long long num = (long long)x * b + (long long)y * a;
                        long long den = (long long)a * b;
                        if (num >= den) break;
                        // min c >= b+1 s.t. num/den + z/c <= 1  <=>  c >= ceil(z * den / (den - num))
                        long long rem = den - num;
                        long long c = (z * den + rem - 1) / rem;
                        if (c <= b) c = b + 1;
                        if (c > max_c) continue;
                        // Build vector
                        vector<int> d;
                        d.reserve(n);
                        for (int i = 0; i < x; ++i) d.push_back(a);
                        for (int i = 0; i < y; ++i) d.push_back(b);
                        for (int i = 0; i < z; ++i) d.push_back((int)c);
                        checked++;
                        if (clock_heuristic(k, d)) continue;
                        int res = solver.solve(k, d, 500000);
                        if (res == 0) {
                            unsat++;
                            double rho = density(d);
                            if (rho < best_rho - 1e-12) {
                                best_rho = rho;
                                best_inst = {a, b, (int)c, x, y, z};
                            }
                            if (unsat <= 10) {
                                cout << "  UNSAT q=3 k=" << k << " d=(" << a << "," << b << "," << c
                                     << ") m=(" << x << "," << y << "," << z << ") n=" << n
                                     << " rho=" << rho << "\n" << flush;
                            }
                        } else if (res == -1) {
                            timeouts++;
                            if (timeouts <= 3) {
                                cout << "  TIMEOUT q=3 k=" << k << " d=(" << a << "," << b << "," << c
                                     << ") m=(" << x << "," << y << "," << z << ") n=" << n << "\n" << flush;
                            }
                        }
                    }
                }
            }
        }
    }
    cout << "q=3 k=" << k << " summary: checked=" << checked << ", unsat=" << unsat
         << ", timeouts=" << timeouts;
    if (!best_inst.empty()) {
        cout << ", best_rho=" << best_rho << " at d=(" << best_inst[0] << "," << best_inst[1] << "," << best_inst[2]
             << ") m=(" << best_inst[3] << "," << best_inst[4] << "," << best_inst[5] << ")";
    }
    cout << "\n" << flush;
}

int main() {
    // 1. Check how (4,5,5,5,7) is scheduled in 3-Visits
    {
        CheckedSolver s;
        vector<int> d = {4, 5, 5, 5, 7};
        int r = s.solve(3, d);
        cout << "3-Visits [4,5,5,5,7]: " << (r == 1 ? "SAT" : "UNSAT") << " sched=";
        if (r == 1) print_vec(s.sched);
        cout << "\n";
    }
    // 2. Exhaustive 3-Visits for n=7
    run_exhaustive_n(3, 7, 1000000);
    // 3. Exhaustive 4-Visits for n=6
    run_exhaustive_n(4, 6, 500000);
    // 4. q=3 sweeps for k=3 (up to n=16) and k=4 (up to n=12)
    run_q3_sweep(3, 16, 20);
    run_q3_sweep(4, 12, 16);
    return 0;
}
