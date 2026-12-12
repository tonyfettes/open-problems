#pragma once

#include <algorithm>
#include <cassert>
#include <cmath>
#include <iostream>
#include <utility>
#include <vector>

namespace visits_search {

// A successful search returns 1, exhaustive failure returns 0 and hitting
// the driver’s node limit returns -1. The drivers use small fixed horizons.
struct KVisitsSolver {
    int k, n, L;
    std::vector<int> d, visits, last_day, sched;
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
        std::sort(cands, cands + nc, [](const Cand& a, const Cand& b) {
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

    int solve(int k_in, const std::vector<int>& deadlines, long long limit = 500000) {
        k = k_in;
        d = deadlines;
        std::sort(d.begin(), d.end());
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

inline bool clock_heuristic(int k, const std::vector<int>& deadlines) {
    int n = (int)deadlines.size();
    std::vector<std::pair<int, int>> groups;
    for (int x : deadlines) {
        if (!groups.empty() && groups.back().first == x) groups.back().second++;
        else groups.push_back({x, 1});
    }
    struct Ev { double t; int g; int idx_in_g; };
    std::vector<Ev> evs;
    evs.reserve(k * n);
    for (int g = 0; g < (int)groups.size(); ++g) {
        int dj = groups[g].first, mj = groups[g].second;
        for (int h = 1; h <= k * mj; ++h) {
            evs.push_back({(double)h * dj / mj, g, (h - 1) % mj});
        }
    }
    std::sort(evs.begin(), evs.end(), [](const Ev& a, const Ev& b) {
        if (std::abs(a.t - b.t) > 1e-12) return a.t < b.t;
        return a.g < b.g;
    });
    std::vector<int> base(groups.size(), 0);
    for (std::size_t g = 1; g < groups.size(); ++g) base[g] = base[g - 1] + groups[g - 1].second;
    std::vector<int> last(n, 0);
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

inline bool edf_heuristic(int k, const std::vector<int>& d) {
    int n = (int)d.size(), L = k * n;
    std::vector<int> vis(n, 0), lst(n, 0);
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

inline double density(const std::vector<int>& d) {
    double s = 0;
    for (int x : d) s += 1.0 / x;
    return s;
}

inline void print_vec(const std::vector<int>& v) {
    std::cout << "[";
    for (std::size_t i = 0; i < v.size(); ++i) {
        if (i) std::cout << ", ";
        std::cout << v[i];
    }
    std::cout << "]";
}

inline long long min_last_deadline(__int128 num, __int128 den, int prev) {
    if (num >= den) return -1;
    __int128 rem = den - num;
    __int128 need = (den + rem - 1) / rem;
    return std::max<long long>(prev, (long long)need);
}

}  // namespace visits_search
