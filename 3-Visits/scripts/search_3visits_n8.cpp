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

// Fast greedy EDF heuristic (tries EDF, if fails tries finishing shortest job early)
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

long long min_last_deadline(__int128 num, __int128 den, int prev) {
    if (num >= den) return -1;
    __int128 rem = den - num;
    __int128 need = (den + rem - 1) / rem;
    return max<long long>(prev, (long long)need);
}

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
