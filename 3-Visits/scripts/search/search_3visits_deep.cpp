#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using namespace std;

struct KVisitsSolver {
    int k, n, L;
    vector<int> d, visits, last_day, sched;
    long long nodes = 0, node_limit = 2000000;
    bool timed_out = false;

    bool check_hall(int day) {
        int rem_days = L - day + 1;
        int cnt[256];
        assert(rem_days <= 255);
        for (int i = 0; i < rem_days; ++i) cnt[i] = 0;

        for (int i = 0; i < n; ++i) {
            int rem = k - visits[i];
            if (rem == 0) continue;
            int due = (visits[i] == 0) ? d[i] : (last_day[i] + d[i]);
            if (due < day) return false;
            for (int s = 0; s < rem; ++s) {
                int idx = due + s * d[i] - day;
                if (idx < rem_days) cnt[idx]++;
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

        int forced = -1;
        for (int i = 0; i < n; ++i) {
            if (visits[i] == k) continue;
            int due = (visits[i] == 0) ? d[i] : (last_day[i] + d[i]);
            if (due == day) {
                if (forced != -1) return false;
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

        struct Cand { int due, di, vis, last, idx; };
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

    int solve(int k_in, const vector<int>& deadlines, long long limit = 2000000) {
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

long long min_last_deadline(__int128 num, __int128 den, int prev) {
    if (num >= den) return -1;
    __int128 rem = den - num;
    __int128 need = (den + rem - 1) / rem;
    return max<long long>(prev, (long long)need);
}

// Fast clock heuristic for k-Visits (same as proofs.md §1):
// Try simple virtual clock first to instantly pass easy instances!
bool clock_heuristic(int k, const vector<int>& deadlines) {
    int n = (int)deadlines.size();
    // Group identical deadlines
    vector<pair<int, int>> groups; // (d, m)
    for (int x : deadlines) {
        if (!groups.empty() && groups.back().first == x) groups.back().second++;
        else groups.push_back({x, 1});
    }
    struct Ev { double t; int g; int idx_in_g; };
    vector<Ev> evs;
    evs.reserve(k * n);
    for (int g = 0; g < (int)groups.size(); ++g) {
        int dj = groups[g].first, mj = groups[g].second;
        for (int h = 1; h <= k * mj; ++h) {
            evs.push_back({(double)h * dj / mj, g, (h - 1) % mj});
        }
    }
    sort(evs.begin(), evs.end(), [](const Ev& a, const Ev& b) {
        if (abs(a.t - b.t) > 1e-12) return a.t < b.t;
        return a.g < b.g;
    });
    // Check validity
    vector<int> base(groups.size(), 0);
    for (size_t g = 1; g < groups.size(); ++g) base[g] = base[g - 1] + groups[g - 1].second;
    vector<int> last(n, 0);
    for (int day = 1; day <= k * n; ++day) {
        int job = base[evs[day - 1].g] + evs[day - 1].idx_in_g;
        int dj = groups[evs[day - 1].g].first;
        if (last[job] == 0) {
            if (day > dj) return false;
        } else {
            if (day - last[job] > dj) return false;
        }
        last[job] = day;
    }
    return true;
}

void run_exhaustive_n(int k, int target_n, long long limit = 1000000) {
    KVisitsSolver solver;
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
    KVisitsSolver solver;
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
        KVisitsSolver s;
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
