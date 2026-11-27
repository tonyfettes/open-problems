#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using namespace std;

struct Fraction {
    __int128 num = 0, den = 1;
    void add(int d) {
        // num/den + 1/d
        __int128 g = std::gcd((long long)den, (long long)d);
        num = num * (d / g) + (den / g);
        den = den * (d / g);
        __int128 g2 = std::gcd((long long)num, (long long)den);
        if (g2 > 1) {
            num /= g2;
            den /= g2;
        }
    }
};

// Exact solver for k-Visits using backtracking with exact multi-visit Hall pruning
// and identical-state symmetry breaking.
struct KVisitsSolver {
    int k;
    int n;
    int L;
    vector<int> d;
    vector<int> visits;
    vector<int> last_day;
    vector<int> sched;
    long long nodes = 0;
    long long node_limit = 5000000;
    bool timed_out = false;

    bool check_hall(int day) {
        // Every remaining visit of job i has an upper bound due_i + s * d_i
        // Collect counts by bucket relative to day (0 .. L - day)
        int rem_days = L - day + 1;
        // Stack buffer for speed
        int cnt[256];
        assert(rem_days <= 255);
        for (int i = 0; i < rem_days; ++i) cnt[i] = 0;

        for (int i = 0; i < n; ++i) {
            int rem = k - visits[i];
            if (rem == 0) continue;
            int due = (visits[i] == 0) ? d[i] : (last_day[i] + d[i]);
            if (due < day) return false;
            for (int s = 0; s < rem; ++s) {
                int u = due + s * d[i];
                int idx = u - day;
                if (idx < rem_days) {
                    cnt[idx]++;
                }
            }
        }
        int acc = 0;
        for (int idx = 0; idx < rem_days; ++idx) {
            acc += cnt[idx];
            if (acc > idx + 1) return false;
        }
        return true;
    }

    bool dfs(int day) {
        if (day > L) return true;
        if (++nodes > node_limit) {
            timed_out = true;
            return false;
        }
        if (!check_hall(day)) return false;

        // Check if any job is forced (due == day)
        int forced = -1;
        for (int i = 0; i < n; ++i) {
            if (visits[i] == k) continue;
            int due = (visits[i] == 0) ? d[i] : (last_day[i] + d[i]);
            if (due == day) {
                if (forced != -1) return false; // Two forced jobs on same day
                forced = i;
            }
        }

        if (forced != -1) {
            int prev_last = last_day[forced];
            visits[forced]++;
            last_day[forced] = day;
            sched[day - 1] = forced;
            if (dfs(day + 1)) return true;
            visits[forced]--;
            last_day[forced] = prev_last;
            return false;
        }

        // Gather candidate jobs sorted by urgency (due, then d_i, then visits desc)
        struct Cand {
            int due, di, vis, last, idx;
        };
        Cand cands[64];
        int nc = 0;
        for (int i = 0; i < n; ++i) {
            if (visits[i] == k) continue;
            int due = (visits[i] == 0) ? d[i] : (last_day[i] + d[i]);
            cands[nc++] = {due, d[i], visits[i], last_day[i], i};
        }
        sort(cands, cands + nc, [](const Cand& a, const Cand& b) {
            if (a.due != b.due) return a.due < b.due;
            if (a.di != b.di) return a.di < b.di;
            if (a.vis != b.vis) return a.vis > b.vis;
            return a.last < b.last;
        });

        for (int c = 0; c < nc; ++c) {
            // Symmetry breaking: skip if identical state (di, vis, last) already tried
            if (c > 0 && cands[c].di == cands[c - 1].di &&
                cands[c].vis == cands[c - 1].vis &&
                cands[c].last == cands[c - 1].last) {
                continue;
            }
            int i = cands[c].idx;
            int prev_last = last_day[i];
            visits[i]++;
            last_day[i] = day;
            sched[day - 1] = i;
            if (dfs(day + 1)) return true;
            visits[i]--;
            last_day[i] = prev_last;
            if (timed_out) return false;
        }
        return false;
    }

    int solve(int k_in, const vector<int>& deadlines, long long limit = 5000000) {
        k = k_in;
        d = deadlines;
        sort(d.begin(), d.end());
        n = (int)d.size();
        L = k * n;
        visits.assign(n, 0);
        last_day.assign(n, 0);
        sched.assign(L, -1);
        nodes = 0;
        node_limit = limit;
        timed_out = false;
        bool ok = dfs(1);
        if (ok) {
            // Independently verify schedule
            vector<int> cnt(n, 0), lst(n, 0);
            for (int t = 1; t <= L; ++t) {
                int j = sched[t - 1];
                assert(j >= 0 && j < n);
                if (cnt[j] == 0) {
                    assert(t <= d[j]);
                } else {
                    assert(t - lst[j] <= d[j]);
                }
                cnt[j]++;
                lst[j] = t;
            }
            for (int i = 0; i < n; ++i) assert(cnt[i] == k);
            return 1;
        }
        return timed_out ? -1 : 0;
    }
};

double density(const vector<int>& d) {
    double s = 0;
    for (int x : d) s += 1.0 / x;
    return s;
}

void print_vec(const vector<int>& v) {
    cout << "[";
    for (size_t i = 0; i < v.size(); ++i) {
        if (i) cout << ", ";
        cout << v[i];
    }
    cout << "]";
}

// Compute exact sum <= 1 check using __int128
bool density_le_one(const vector<int>& d) {
    // Use lcm or incremental exact fraction
    __int128 num = 0, den = 1;
    for (int x : d) {
        __int128 g = std::gcd((long long)den, (long long)x);
        num = num * (x / g) + (den / g);
        den = den * (x / g);
        if (num > den) return false;
        __int128 g2 = std::gcd((long long)num, (long long)den);
        if (g2 > 1) { num /= g2; den /= g2; }
    }
    return num <= den;
}

// Given prefix d[0..n-2] with exact fraction num/den < 1, find minimum d_{n-1} >= prev s.t. total <= 1
// i.e., 1/d_last <= (den - num)/den  <=>  d_last >= ceil(den / (den - num))
long long min_last_deadline(__int128 num, __int128 den, int prev) {
    if (num >= den) return -1;
    __int128 rem = den - num;
    __int128 need = (den + rem - 1) / rem;
    return max<long long>(prev, (long long)need);
}

void run_exhaustive_n(int k, int max_n) {
    KVisitsSolver solver;
    cout << "=== Exhaustive " << k << "-Visits (density <= 1) up to n=" << max_n << " ===\n";
    for (int n = 3; n <= max_n; ++n) {
        int max_d = k * (n - 1); // if d_n >= k*(n-1)+1, reduces to n-1
        long long checked = 0, unsat = 0, timeouts = 0;
        double best_unsat_rho = 2.0;
        vector<int> best_unsat;
        vector<int> cur(n);

        auto rec = [&](auto&& self, int idx, int start_d, __int128 num, __int128 den) -> void {
            if (idx == n - 1) {
                long long dn = min_last_deadline(num, den, start_d);
                if (dn < 0 || dn > max_d) return;
                cur[n - 1] = (int)dn;
                checked++;
                int res = solver.solve(k, cur, 2000000);
                if (res == 0) {
                    unsat++;
                    double rho = density(cur);
                    if (rho < best_unsat_rho - 1e-12) {
                        best_unsat_rho = rho;
                        best_unsat = cur;
                    }
                    if (unsat <= 5) {
                        cout << "  UNSAT n=" << n << " d=";
                        print_vec(cur);
                        cout << " rho=" << rho << "\n";
                    }
                } else if (res == -1) {
                    timeouts++;
                    if (timeouts <= 3) {
                        cout << "  TIMEOUT n=" << n << " d=";
                        print_vec(cur);
                        cout << " rho=" << density(cur) << "\n";
                    }
                }
                return;
            }
            // Need remaining (n - idx) jobs each >= d_val to fit in remaining density (den - num)/den
            // Actually even with d = max_d, remaining density >= (n - idx) / max_d?
            // Wait: if we pick d_val, since d_idx <= ... <= d_{n-1} <= max_d,
            // min possible remaining density is (n - idx)/max_d, no, wait:
            // we only need num/den + 1/d_val + (n-1-idx)/max_d <= 1!
            // Actually just check num/den + 1/d_val < 1.
            for (int dv = start_d; dv <= max_d; ++dv) {
                // Quick float lower bound check: if num/den + (n-idx)/max_d > 1 + 1e-9 break
                __int128 g = std::gcd((long long)den, (long long)dv);
                __int128 nnum = num * (dv / g) + (den / g);
                __int128 nden = den * (dv / g);
                if (nnum >= nden) continue; // need strictly < 1 since more jobs remain
                // Check if even setting all remaining jobs to max_d exceeds 1
                // nnum/nden + (n-1-idx)/max_d <= 1
                if (nnum * max_d + (__int128)(n - 1 - idx) * nden > nden * max_d) continue;
                __int128 g2 = std::gcd((long long)nnum, (long long)nden);
                if (g2 > 1) { nnum /= g2; nden /= g2; }
                cur[idx] = dv;
                self(self, idx + 1, dv, nnum, nden);
            }
        };

        rec(rec, 0, 2, 0, 1);
        cout << "  n=" << n << ": checked=" << checked << ", unsat=" << unsat << ", timeouts=" << timeouts;
        if (!best_unsat.empty()) {
            cout << ", min_unsat_rho=" << best_unsat_rho << " at ";
            print_vec(best_unsat);
        }
        cout << "\n" << flush;
    }
}

void run_targeted_pinwheel_hard() {
    KVisitsSolver solver;
    cout << "\n=== Targeted Pinwheel-hard & interesting instances (k=2,3,4,5) ===\n";
    vector<vector<int>> cases = {
        {2, 3, 5},
        {2, 3, 6},
        {2, 3, 7},
        {2, 3, 8},
        {2, 3, 9},
        {2, 3, 10},
        {2, 4, 6, 12},
        {2, 4, 5, 20},
        {2, 4, 5, 21},
        {2, 4, 7, 10, 140},
        {2, 5, 5, 10},
        {3, 3, 4, 12},
        {3, 3, 5, 8},
        {3, 4, 4, 6},
        {3, 4, 5, 5},
        {3, 4, 5, 6, 20},
        {2, 3, 12, 12},
        {2, 3, 13, 13},
        {2, 4, 7, 14, 15},
        {2, 4, 6, 13},
        {3, 3, 5, 9},
    };
    for (const auto& c : cases) {
        print_vec(c);
        cout << " (rho=" << density(c) << "):";
        for (int k = 2; k <= 5; ++k) {
            int r = solver.solve(k, c, 2000000);
            cout << " k=" << k << ":" << (r == 1 ? "SAT" : (r == 0 ? "UNSAT" : "TO"));
        }
        cout << "\n";
    }
}

// Check distinct deadlines for 3-Visits: compare counting condition H(u)+H(u/2)+H(u/3)<=u vs actual schedulability
void run_distinct_3visits(int max_n) {
    KVisitsSolver solver;
    cout << "\n=== 3-Visits Distinct Deadlines (n <= " << max_n << ") ===\n";
    for (int n = 3; n <= max_n; ++n) {
        int max_d = 3 * (n - 1);
        long long total = 0, count_ok = 0, sat = 0, count_ok_but_unsat = 0;
        double min_unsat_rho = 10.0;
        vector<int> min_unsat_set;
        vector<int> first_gap;
        vector<int> cur(n);

        auto rec = [&](auto&& self, int idx, int start_d) -> void {
            if (idx == n) {
                total++;
                // Check counting condition: H(u) + H(u/2) + H(u/3) <= u for 1 <= u <= 3n
                bool cok = true;
                for (int u = 1; u <= 3 * n; ++u) {
                    int h1 = 0, h2 = 0, h3 = 0;
                    for (int x : cur) {
                        if (x <= u) h1++;
                        if (x <= u / 2) h2++;
                        if (x <= u / 3) h3++;
                    }
                    if (h1 + h2 + h3 > u) { cok = false; break; }
                }
                if (!cok) return;
                count_ok++;
                int r = solver.solve(3, cur, 500000);
                if (r == 1) {
                    sat++;
                } else if (r == 0) {
                    count_ok_but_unsat++;
                    double rho = density(cur);
                    if (first_gap.empty()) first_gap = cur;
                    if (rho < min_unsat_rho - 1e-12) {
                        min_unsat_rho = rho;
                        min_unsat_set = cur;
                    }
                }
                return;
            }
            int limit = max_d - (n - 1 - idx);
            for (int dv = start_d; dv <= limit; ++dv) {
                cur[idx] = dv;
                self(self, idx + 1, dv + 1);
            }
        };
        rec(rec, 0, 1);
        cout << "  n=" << n << ": total=" << total << ", count_ok=" << count_ok
             << ", sat=" << sat << ", count_ok_but_unsat=" << count_ok_but_unsat;
        if (!min_unsat_set.empty()) {
            cout << ", min_gap_rho=" << min_unsat_rho << " at ";
            print_vec(min_unsat_set);
        }
        cout << "\n" << flush;
    }
}

int main() {
    run_targeted_pinwheel_hard();
    run_exhaustive_n(3, 6);
    run_exhaustive_n(4, 5);
    run_distinct_3visits(7);
    return 0;
}
