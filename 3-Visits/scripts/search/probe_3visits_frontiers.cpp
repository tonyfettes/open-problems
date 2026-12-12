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
    long long nodes = 0, node_limit = 500000;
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

    int solve(int k_in, const vector<int>& deadlines, long long limit = 500000) {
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
        if (ok) return 1;
        return timed_out ? -1 : 0;
    }
};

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
        for (int h = 1; h <= k * mj; ++h) {
            evs.push_back({(double)h * dj / mj, g, (h - 1) % mj});
        }
    }
    sort(evs.begin(), evs.end(), [](const Ev& a, const Ev& b) {
        if (abs(a.t - b.t) > 1e-12) return a.t < b.t;
        return a.g < b.g;
    });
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

bool edf_heuristic(int k, const vector<int>& d) {
    int n = (int)d.size(), L = k * n;
    vector<int> vis(n, 0), lst(n, 0);
    for (int day = 1; day <= L; ++day) {
        int best = -1, best_due = 1e9;
        for (int i = 0; i < n; ++i) {
            if (vis[i] == k) continue;
            int due = (vis[i] == 0) ? d[i] : lst[i] + d[i];
            if (due < day) return false;
            if (due < best_due || (due == best_due && d[i] < d[best])) {
                best_due = due;
                best = i;
            }
        }
        vis[best]++;
        lst[best] = day;
    }
    return true;
}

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

// Probe 1: q=3 sweep for 3-Visits up to n=22, a<=24
void probe_q3_wide() {
    KVisitsSolver solver;
    cout << "=== Probe 1: 3-Visits q=3 wide sweep (n <= 22, a <= 24, rho <= 1) ===\n";
    long long checked = 0, fast_pass = 0, unsat = 0, timeouts = 0;
    for (int n = 17; n <= 22; ++n) {
        int max_c = 3 * (n - 1);
        for (int a = 2; a <= min(24, max_c - 2); ++a) {
            for (int x = 1; x < min(a, n - 1); ++x) {
                for (int b = a + 1; b <= max_c - 1; ++b) {
                    for (int y = 1; x + y < n; ++y) {
                        int z = n - x - y;
                        long long num = (long long)x * b + (long long)y * a;
                        long long den = (long long)a * b;
                        if (num >= den) break;
                        long long rem = den - num;
                        long long c = (z * den + rem - 1) / rem;
                        if (c <= b) c = b + 1;
                        if (c > max_c) continue;
                        vector<int> d;
                        d.reserve(n);
                        for (int i = 0; i < x; ++i) d.push_back(a);
                        for (int i = 0; i < y; ++i) d.push_back(b);
                        for (int i = 0; i < z; ++i) d.push_back((int)c);
                        checked++;
                        if (edf_heuristic(3, d) || clock_heuristic(3, d)) {
                            fast_pass++;
                            continue;
                        }
                        int res = solver.solve(3, d, 300000);
                        if (res == 0) {
                            unsat++;
                            cout << "  UNSAT q=3 n=" << n << " d=(" << a << "," << b << "," << c
                                 << ") m=(" << x << "," << y << "," << z << ") rho=" << density(d) << "\n" << flush;
                        } else if (res == -1) {
                            timeouts++;
                            if (timeouts <= 10) {
                                cout << "  TIMEOUT q=3 n=" << n << " d=(" << a << "," << b << "," << c
                                     << ") m=(" << x << "," << y << "," << z << ") rho=" << density(d) << "\n" << flush;
                            }
                        }
                    }
                }
            }
        }
    }
    cout << "Probe 1 summary: checked=" << checked << ", fast_pass=" << fast_pass
         << ", unsat=" << unsat << ", timeouts=" << timeouts << "\n" << flush;
}

// Probe 2: q=4 sweep for 3-Visits (n <= 13, a <= 14, rho <= 1)
void probe_q4_sweep() {
    KVisitsSolver solver;
    cout << "\n=== Probe 2: 3-Visits q=4 sweep (n <= 13, a <= 14, rho <= 1) ===\n";
    long long checked = 0, fast_pass = 0, unsat = 0, timeouts = 0;
    for (int n = 4; n <= 13; ++n) {
        int max_d = 3 * (n - 1);
        for (int a = 2; a <= min(14, max_d - 3); ++a) {
            for (int x = 1; x < min(a, n - 2); ++x) {
                for (int b = a + 1; b <= max_d - 2; ++b) {
                    for (int y = 1; x + y < n - 1; ++y) {
                        __int128 num2 = (__int128)x * b + (__int128)y * a;
                        __int128 den2 = (__int128)a * b;
                        if (num2 >= den2) break;
                        for (int c = b + 1; c <= max_d - 1; ++c) {
                            for (int z = 1; x + y + z < n; ++z) {
                                int w = n - x - y - z;
                                __int128 num3 = num2 * c + (__int128)z * den2;
                                __int128 den3 = den2 * c;
                                if (num3 >= den3) break;
                                __int128 rem = den3 - num3;
                                __int128 dd = ((__int128)w * den3 + rem - 1) / rem;
                                if (dd <= c) dd = c + 1;
                                if (dd > max_d) continue;
                                vector<int> d;
                                d.reserve(n);
                                for (int i = 0; i < x; ++i) d.push_back(a);
                                for (int i = 0; i < y; ++i) d.push_back(b);
                                for (int i = 0; i < z; ++i) d.push_back(c);
                                for (int i = 0; i < w; ++i) d.push_back((int)dd);
                                checked++;
                                if (edf_heuristic(3, d) || clock_heuristic(3, d)) {
                                    fast_pass++;
                                    continue;
                                }
                                int res = solver.solve(3, d, 300000);
                                if (res == 0) {
                                    unsat++;
                                    cout << "  UNSAT q=4 n=" << n << " d=(" << a << "," << b << "," << c << "," << (long long)dd
                                         << ") m=(" << x << "," << y << "," << z << "," << w << ") rho=" << density(d) << "\n" << flush;
                                } else if (res == -1) {
                                    timeouts++;
                                    if (timeouts <= 10) {
                                        cout << "  TIMEOUT q=4 n=" << n << " d=(" << a << "," << b << "," << c << "," << (long long)dd
                                             << ") m=(" << x << "," << y << "," << z << "," << w << ") rho=" << density(d) << "\n" << flush;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    cout << "Probe 2 summary: checked=" << checked << ", fast_pass=" << fast_pass
         << ", unsat=" << unsat << ", timeouts=" << timeouts << "\n" << flush;
}

// Probe 3: Distinct deadlines for 3-Visits: minimum UNSAT density for each n=3..8
void probe_distinct_min_unsat() {
    KVisitsSolver solver;
    cout << "\n=== Probe 3: 3-Visits Distinct Deadlines minimum UNSAT density (n=3..8, rho <= 1.15) ===\n";
    for (int n = 3; n <= 8; ++n) {
        int max_d = 3 * (n - 1);
        double best_rho = 10.0;
        vector<int> best_set;
        long long checked = 0, unsat = 0;
        vector<int> cur(n);

        auto rec = [&](auto&& self, int idx, int start_d, double rho_so_far) -> void {
            if (idx == n) {
                if (rho_so_far > 1.15) return;
                checked++;
                if (edf_heuristic(3, cur) || clock_heuristic(3, cur)) return;
                int r = solver.solve(3, cur, 300000);
                if (r == 0) {
                    unsat++;
                    if (rho_so_far < best_rho - 1e-12) {
                        best_rho = rho_so_far;
                        best_set = cur;
                    }
                }
                return;
            }
            int limit = max_d - (n - 1 - idx);
            for (int dv = start_d; dv <= limit; ++dv) {
                double nrho = rho_so_far + 1.0 / dv;
                // Lower bound on remaining density
                double min_rem = 0;
                for (int j = 0; j < n - 1 - idx; ++j) min_rem += 1.0 / (max_d - j);
                if (nrho + min_rem > 1.15 + 1e-9) continue;
                // Upper bound on remaining density: if even taking smallest remaining can't reach > 1.0
                // Wait: we WANT to check <= 1.0 too! So don't skip low rho!
                cur[idx] = dv;
                self(self, idx + 1, dv + 1, nrho);
            }
        };
        rec(rec, 0, 2, 0.0);
        cout << "  n=" << n << ": checked=" << checked << ", unsat=" << unsat;
        if (!best_set.empty()) {
            cout << ", min_unsat_rho=" << best_rho << " at ";
            print_vec(best_set);
        }
        cout << "\n" << flush;
    }
}

int main() {
    probe_q3_wide();
    probe_q4_sweep();
    probe_distinct_min_unsat();
    return 0;
}
