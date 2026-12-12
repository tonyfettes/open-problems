// Rule out requested subranges of minima 6 through 16 in a global
// minimum-task counterexample to density-one 3-Visits. Run from 3-Visits:
//   c++ -O3 -pthread -std=c++17 scripts/small_minima/check_least_minimum.cpp -o /tmp/check-least
//   /tmp/check-least 6
// Optional second-deadline range: /tmp/check-least 8 8 23
// Optional task-count range: /tmp/check-least 8 8 23 10 54
// Optional per-size box budget (0 = unlimited), after the task-count range.
// CHECK_LEAST_WORDS may name a file of additional word proposals.
// CHECK_LEAST_CACHE=0 disables the Pareto cache; default 1024 for a<=8, 8192 for a>=9.
// CHECK_LEAST_DUMP_WORDS optionally appends canonical certificates to a file.
// CHECK_LEAST_JOBS sets worker thread count across (second, n) pairs (default 1).
//
// Global minimality supplies a schedule for every smaller density-one
// instance, including a suffix whose deadlines have been tightened below the
// original minimum. See notes/density_bounds/three_date_span.md and notes/small_minima/minimum_five.md.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
using std::array;
using std::int64_t;
using std::max;
using std::min;

constexpr int MAX_N = 110;
constexpr int MAX_DAY = 3 * MAX_N;
static_assert(MAX_N <= UINT8_MAX);
static_assert(MAX_DAY <= UINT16_MAX);
using Deadlines = array<int, MAX_N>;
using Word = array<uint8_t, MAX_DAY>;
array<std::vector<Word>, MAX_N + 1> extra_words;

// Optional external word proposals. Each row is n followed by 3*n labels.
// Nothing from the file can certify a box without valid() replay.
void load_words() {
  const char *path = std::getenv("CHECK_LEAST_WORDS");
  if (!path) return;
  std::ifstream in(path);
  if (!in) throw std::runtime_error("cannot open CHECK_LEAST_WORDS");
  int size;
  while (in >> size) {
    if (size < 1 || size > MAX_N) throw std::runtime_error("bad word size");
    Word w{};
    for (int i = 0; i < 3 * size; ++i) {
      int label;
      if (!(in >> label) || label < 0 || label >= size)
        throw std::runtime_error("bad word label");
      w[i] = static_cast<uint8_t>(label);
    }
    extra_words[size].push_back(w);
  }
  if (!in.eof()) throw std::runtime_error("bad word file");
}

struct Counts {
  int64_t boxes = 0, words = 0, cuts = 0, empty = 0, structural = 0;
};
struct CacheCounts {
  uint64_t hits = 0, probes = 0, inserts = 0, dominated = 0, evictions = 0,
           peak = 0, edf = 0, clock = 0, dfs = 0;
};
int64_t box_limit = 0;
int cache_capacity = 1024;
struct BoxLimit {};
struct NoCertificate {};

// All estimates are integers in units of 1/Q. Over the supported range the
// largest numerator in a chord evaluation fits in __int128 (and int64_t).
// Prefix sums and dual sums are bounded well within int64_t.
constexpr int64_t Q = int64_t{1} << 44;
static_assert(Q < INT64_MAX / (MAX_DAY * MAX_DAY + 1));
static_assert(Q < INT64_MAX / (64 * MAX_N));
static_assert(Q < INT64_MAX / (MAX_N * MAX_DAY + 1));
// Event sort keys and all integer day arithmetic fit in signed int.
static_assert(int64_t{3} * 65536 * MAX_DAY <= INT32_MAX);
static_assert(int64_t{2} * MAX_DAY * MAX_DAY <= INT32_MAX);
static_assert(int64_t{2} * MAX_DAY * 1024 + 8 * MAX_N <= INT32_MAX);
int64_t down[MAX_DAY + 1], up[MAX_DAY + 1];
int64_t ceiling(int64_t a, int64_t b) { return (a + b - 1) / b; }

// Each cached profile has a canonical word, relabelled by increasing maximum gap.
struct Certificate {
  array<uint16_t, MAX_N> req{};
  Word word{};
  int sum = 0;
};

// Each mask in prepare_dual chooses one or both shortest jobs and real dates
// for their three visits. Subtracting h[d] from deadline d leaves a legal
// free-day deadline, since every d-day interval contains at most h[d] reserved
// days. For a >= 9, 3-task reservation tables indexed by q = l[2] also reserve
// three legal dates for a third task of deadline at least q.
struct DualBox {
  int64_t budget;
  array<array<int64_t, MAX_DAY + 1>, MAX_DAY + 1> upper;
};
using Windows = array<int, MAX_DAY + 1>;

template <size_t K>
Windows window_counts_arr(const array<int, K> &dates, int count) {
  Windows h{};
  for (int d = 1; d <= MAX_DAY; ++d)
    for (int i = 0; i < count; ++i) {
      int j = i;
      while (j < count && dates[j] - dates[i] < d) ++j;
      h[d] = max(h[d], j - i);
    }
  return h;
}

struct BranchDuals {
  std::vector<DualBox> duals;
  array<std::vector<DualBox>, MAX_DAY + 1> dual3;
};

void build_branch_duals(int a, int p, BranchDuals &out) {
  if (a < 7 || p < a || p >= 3 * a)
    throw std::logic_error("invalid dual domain");
  out.duals.clear();
  for (auto &v : out.dual3) v.clear();

  if (a <= 8) {
    for (int mask : {3, 1, 2}) {
      Windows best{};
      int score = 1000000;
      bool found = false;
      for (int x = 1; x <= a; ++x)
        for (int y = 1; y <= p; ++y)
          for (int advance = 0; advance <= 1; ++advance) {
            array<int, 6> dates{};
            dates.fill(MAX_DAY + 1);
            int used = 0;
            if (mask & 1)
              for (int k = 0; k < 3; ++k)
                dates[used++] = x + k * a - (k == 2 ? advance : 0);
            if (mask & 2)
              for (int k = 0; k < 3; ++k)
                dates[used++] = y + k * p;
            bool legal = true;
            for (int i = 0; i < used; i += 3) {
              int deadline = (i == 0 && (mask & 1)) ? a : p, previous = 0;
              for (int j = i; j < i + 3; ++j) {
                int gap = dates[j] - previous;
                if (gap < 1 || gap > deadline) legal = false;
                previous = dates[j];
              }
            }
            if (!legal) continue;
            std::sort(dates.begin(), dates.end());
            if (std::adjacent_find(dates.begin(), dates.begin() + used) !=
                dates.begin() + used)
              continue;
            Windows h = window_counts_arr(dates, used);
            int s = 0;
            for (int d = p; d <= MAX_DAY; ++d) s += h[d];
            if (s < score) {
              score = s;
              best = h;
              found = true;
            }
          }
      if (!found) continue;
      for (int numerator : {8, 9, 10, 11, 12, 14, 16}) {
        out.duals.emplace_back();
        DualBox &table = out.duals.back();
        table.budget = 8 * Q - numerator * (Q - down[a] - down[p]);
        if (!(mask & 1)) table.budget -= 8 * up[a - best[a]];
        if (!(mask & 2)) table.budget -= 8 * up[p - best[p]];
        for (int lo = p; lo <= MAX_DAY; ++lo) {
          int64_t peak = INT64_MIN;
          for (int hi = lo; hi <= MAX_DAY; ++hi) {
            peak = max(peak, 8 * up[hi - best[hi]] - numerator * down[hi]);
            table.upper[lo][hi] = peak;
          }
        }
      }
    }
    return;
  }

  // Enhanced dual tables for a >= 9: weight calendar discrepancy by reciprocal
  // density loss 1/(d-h[d]) - 1/d and precompute 3-task extensions for q = l[2].
  struct Cand6 {
    int64_t score;
    array<int, 6> dates;
  };
  std::vector<Cand6> cands6;
  for (int mask : {3, 1, 2}) {
    Windows best{};
    int64_t best_score = INT64_MAX;
    bool found = false;
    int max_adv_a = min(3, a - 1), max_adv_p = min(3, p - 1);
    for (int x = 1; x <= a; ++x)
      for (int adv1 = 0; adv1 <= (mask == 2 ? 0 : max_adv_a); ++adv1)
        for (int adv2 = 0; adv2 <= (mask == 2 ? 0 : max_adv_a); ++adv2) {
          if ((mask & 1) && (a - adv1 < 1 || a - adv2 < 1)) continue;
          int y_lim = (mask & 2) ? p : 1;
          for (int y = 1; y <= y_lim; ++y)
            for (int padv = 0; padv <= ((mask & 2) ? max_adv_p : 0); ++padv) {
              if ((mask & 2) && p - padv < 1) continue;
              array<int, 6> dates{};
              dates.fill(MAX_DAY + 1);
              int used = 0;
              if (mask & 1) {
                dates[used++] = x;
                dates[used++] = x + a - adv1;
                dates[used++] = x + 2 * a - adv1 - adv2;
              }
              if (mask & 2) {
                dates[used++] = y;
                dates[used++] = y + p - padv;
                dates[used++] = y + 2 * p - padv;
              }
              if (dates[used - 1] > MAX_DAY) continue;
              std::sort(dates.begin(), dates.begin() + used);
              if (std::adjacent_find(dates.begin(), dates.begin() + used) !=
                  dates.begin() + used)
                continue;
              Windows h = window_counts_arr(dates, used);
              if (p <= h[p] || a <= h[a]) continue;
              int64_t s = 0;
              int lim = min(MAX_DAY, 4 * p + 20);
              for (int d = p; d <= lim; ++d) s += (up[d - h[d]] - down[d]);
              if (s < best_score) {
                best_score = s;
                best = h;
                found = true;
              }
              if (mask == 3 && padv == 0 && adv1 == adv2)
                cands6.push_back({s, dates});
            }
        }
    if (!found) continue;
    for (int numerator : {8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 24}) {
      out.duals.emplace_back();
      DualBox &table = out.duals.back();
      table.budget = 8 * Q - numerator * (Q - down[a] - down[p]);
      if (!(mask & 1)) table.budget -= 8 * up[a - best[a]];
      if (!(mask & 2)) table.budget -= 8 * up[p - best[p]];
      for (int lo = p; lo <= MAX_DAY; ++lo) {
        int64_t peak = INT64_MIN;
        for (int hi = lo; hi <= MAX_DAY; ++hi) {
          peak = max(peak, 8 * up[hi - best[hi]] - numerator * down[hi]);
          table.upper[lo][hi] = peak;
        }
      }
    }
  }

  std::sort(cands6.begin(), cands6.end(),
            [](const Cand6 &x, const Cand6 &y) { return x.score < y.score; });
  array<array<int, 6>, 4> top_cal6{};
  int top_cnt = 0;
  for (const auto &c : cands6) {
    if (top_cnt >= 4) break;
    bool dup = false;
    for (int i = 0; i < top_cnt; ++i)
      if (top_cal6[i] == c.dates) dup = true;
    if (!dup) top_cal6[top_cnt++] = c.dates;
  }
  if (top_cnt == 0) return;

  int max_q = min(MAX_DAY, 3 * a);
  for (int q = p; q <= max_q; ++q) {
    Windows best_h{};
    int64_t best_score = INT64_MAX;
    bool found = false;
    for (int c = 0; c < top_cnt; ++c) {
      const auto &base = top_cal6[c];
      for (int z = 1; z <= q; ++z)
        for (int adv = 0; adv <= min(4, q - 1); adv += 2) {
          int z1 = z, z2 = z + q - adv, z3 = z2 + q - adv;
          if (z3 > MAX_DAY) continue;
          bool coll = false;
          for (int b : base)
            if (b == z1 || b == z2 || b == z3) {
              coll = true;
              break;
            }
          if (coll) continue;
          array<int, 9> dates9 = {base[0], base[1], base[2], base[3], base[4],
                                  base[5], z1,      z2,      z3};
          std::sort(dates9.begin(), dates9.end());
          Windows h = window_counts_arr(dates9, 9);
          if (q <= h[q]) continue;
          int64_t s = 0;
          int lim = min(MAX_DAY, 3 * q + 20);
          for (int d = q; d <= lim; ++d) s += (up[d - h[d]] - down[d]);
          if (s < best_score) {
            best_score = s;
            best_h = h;
            found = true;
          }
        }
    }
    if (!found) continue;
    auto &vec = out.dual3[q];
    for (int numerator : {8, 9, 10, 11, 12, 14, 16, 20}) {
      vec.emplace_back();
      DualBox &table = vec.back();
      table.budget = numerator;  // numerator stored; u[2] applied per box
      for (int lo = q; lo <= MAX_DAY; ++lo) {
        int64_t peak = INT64_MIN;
        for (int hi = lo; hi <= MAX_DAY; ++hi) {
          peak = max(peak, 8 * up[hi - best_h[hi]] - numerator * down[hi]);
          table.upper[lo][hi] = peak;
        }
      }
    }
  }
}

// Per-(second, n) isolated solver state for deterministic multi-threading.
struct Solver {
  int n = 0;
  const BranchDuals *branch_duals = nullptr;
  Counts counts{};
  CacheCounts cache_counts{};
  std::vector<Certificate> frontier;
  std::vector<Word> dumped_words;
  int64_t prefix_bound[MAX_N + 1]{};
  int near_idx = -1;
  bool record_dump = false;

  bool valid(const Deadlines &d, const Word &word) const {
    Deadlines cnt{}, last{};
    for (int day = 1; day <= 3 * n; ++day) {
      int job = word[day - 1];
      if (job < 0 || job >= n || ++cnt[job] > 3 || day - last[job] > d[job])
        return false;
      last[job] = day;
    }
    return true;
  }

  Certificate canonicalize(const Word &w) const {
    Deadlines count{}, last{}, req{};
    for (int day = 1; day <= 3 * n; ++day) {
      int j = w[day - 1];
      if (j < 0 || j >= n || ++count[j] > 3)
        throw std::runtime_error("invalid cached word");
      req[j] = max(req[j], day - last[j]);
      last[j] = day;
    }
    array<std::pair<int, int>, MAX_N> order{};
    for (int j = 0; j < n; ++j) {
      if (count[j] != 3)
        throw std::runtime_error("invalid cached multiplicity");
      order[j] = {req[j], j};
    }
    std::sort(order.begin(), order.begin() + n);
    Certificate c;
    Deadlines rank{}, d{};
    for (int j = 0; j < n; ++j) {
      c.req[j] = d[j] = order[j].first;
      c.sum += d[j];
      rank[order[j].second] = j;
    }
    for (int day = 0; day < 3 * n; ++day)
      c.word[day] = static_cast<uint8_t>(rank[w[day]]);
    if (!valid(d, c.word))
      throw std::runtime_error("canonical replay failed");
    return c;
  }

  // Eviction only loses an optional speedup, never a search obligation.
  bool dominates(const Certificate &a, const Certificate &b) const {
    if (a.sum > b.sum || a.req[n - 1] > b.req[n - 1] || a.req[0] > b.req[0])
      return false;
    for (int j = 0; j < n; ++j)
      if (a.req[j] > b.req[j]) return false;
    return true;
  }

  void remember(const Word &w) {
    if (!cache_capacity) return;
    Certificate c = canonicalize(w);
    for (const auto &old : frontier)
      if (dominates(old, c)) {
        ++cache_counts.dominated;
        return;
      }
    frontier.erase(
        std::remove_if(frontier.begin(), frontier.end(),
                       [&](const Certificate &old) { return dominates(c, old); }),
        frontier.end());
    if (int(frontier.size()) >= cache_capacity) {
      frontier.erase(frontier.begin());
      ++cache_counts.evictions;
    }
    frontier.push_back(c);
    ++cache_counts.inserts;
    cache_counts.peak = max(cache_counts.peak, uint64_t(frontier.size()));
    if (record_dump) dumped_words.push_back(c.word);
  }

  bool cached(const Deadlines &d) {
    near_idx = -1;
    if (!cache_capacity || frontier.empty()) return false;
    ++cache_counts.probes;
    int sum = 0;
    for (int j = 0; j < n; ++j) sum += d[j];
    int best_excess = 8;
    int checked_near = 0;
    // DFS visits nearby corners consecutively; try recent words first.
    for (int idx = int(frontier.size()) - 1; idx >= 0; --idx) {
      const auto &c = frontier[idx];
      if (c.sum <= sum && c.req[n - 1] <= d[n - 1] && c.req[0] <= d[0]) {
        int j = 0;
        while (j < n && c.req[j] <= d[j]) ++j;
        if (j == n) {
          if (!valid(d, c.word))
            throw std::runtime_error("cache replay failed");
          ++cache_counts.hits;
          return true;
        }
        if (d[0] >= 9 && checked_near < 48) {
          ++checked_near;
          int ex = 0;
          for (int k = j; k < n && ex < best_excess; ++k)
            if (c.req[k] > d[k]) ex += c.req[k] - d[k];
          if (ex < best_excess) {
            best_excess = ex;
            near_idx = idx;
          }
        }
      } else if (d[0] >= 9 && checked_near < 24 && c.sum <= sum + 6) {
        ++checked_near;
        int ex = 0;
        for (int k = 0; k < n && ex < best_excess; ++k)
          if (c.req[k] > d[k]) ex += c.req[k] - d[k];
        if (ex < best_excess) {
          best_excess = ex;
          near_idx = idx;
        }
      }
    }
    return false;
  }

  bool certify(const Deadlines &d, const Word &w) {
    if (!valid(d, w)) return false;
    remember(w);
    return true;
  }

  bool early_deadlines(const Deadlines &d) {
    ++cache_counts.edf;
    Word word{};
    for (int head = 0; head <= min(4, n); ++head) {
      if (head && 3 * head - 2 > d[head - 1]) break;
      for (int j = 0; j < 3 * head; ++j)
        word[j] = static_cast<uint8_t>(j / 3);
      for (int mode = 0; mode < 4; ++mode) {
        Deadlines cnt{}, last{};
        for (int day = 3 * head + 1; day <= 3 * n; ++day) {
          int winner = -1, best = 100000000;
          for (int j = head; j < n; ++j) {
            if (cnt[j] == 3) continue;
            int rank = (mode & 2) ? j : -j, remaining = (3 - cnt[j]) * (n + 1);
            int tie = (mode & 1) ? 5 * rank - remaining : rank + remaining;
            int cost = (last[j] + d[j]) * 1024 + tie;
            if (cost < best) {
              best = cost;
              winner = j;
            }
          }
          if (last[winner] + d[winner] < day) break;
          word[day - 1] = static_cast<uint8_t>(winner);
          last[winner] = day;
          ++cnt[winner];
          if (day == 3 * n && certify(d, word)) return true;
        }
      }
    }
    return false;
  }

  bool clock_words(const Deadlines &d, int attempts) {
    ++cache_counts.clock;
    // Deterministic proposals. Only the physical replay can certify a box.
    struct Event {
      int when, job;
    };
    std::uint32_t seed = 20261209;
    Word word{};
    for (int mode = 0; mode < attempts; ++mode) {
      array<Event, MAX_DAY> events{};
      int t = 0;
      for (int i = 0; i < n;) {
        int k = i + 1;
        while (k < n && d[k] == d[i]) ++k;
        seed = 1664525u * seed + 1013904223u;
        int shift = (mode == 0)   ? 65535
                    : (mode == 1) ? 0
                                  : static_cast<int>(seed >> 16);
        for (int j = i; j < k; ++j) {
          int phase = ((j - i) * 65536 + shift) / (k - i);
          for (int c = 0; c < 3; ++c)
            events[t++] = {(phase + c * 65536) * d[j], j};
        }
        i = k;
      }
      std::sort(events.begin(), events.begin() + t,
                [](const Event &a, const Event &b) {
                  return a.when == b.when ? a.job < b.job : a.when < b.when;
                });
      for (int day = 0; day < t; ++day)
        word[day] = static_cast<uint8_t>(events[day].job);
      if (certify(d, word)) return true;
    }
    return false;
  }

  // Deterministic day-swap local repair + slack polishing for a >= 9.
  // Only valid() replay inside certify() can certify a box.
  bool local_words(const Deadlines &d, int restarts, int max_steps) {
    ++cache_counts.clock;
    int T = 3 * n;
    uint32_t seed = 20261211u ^ (uint32_t(n) * 2654435761u) ^
                    uint32_t(d[1] * 40503u) ^ uint32_t(d[n - 1] * 131u);
    auto rng = [&]() -> uint32_t {
      seed ^= seed << 13;
      seed ^= seed >> 17;
      seed ^= seed << 5;
      return seed;
    };
    auto sort3 = [](array<int, 3> &a) {
      if (a[0] > a[1]) std::swap(a[0], a[1]);
      if (a[1] > a[2]) std::swap(a[1], a[2]);
      if (a[0] > a[1]) std::swap(a[0], a[1]);
    };
    struct Event {
      int when, job;
    };
    for (int r = 0; r < restarts; ++r) {
      Word w{};
      array<array<int, 3>, MAX_N> pos{};
      Deadlines cnt{};
      if (r == 0 && near_idx >= 0 && near_idx < int(frontier.size())) {
        w = frontier[near_idx].word;
        for (int day = 0; day < T; ++day) {
          int j = w[day];
          pos[j][cnt[j]++] = day + 1;
        }
      } else {
        array<Event, MAX_DAY> ev{};
        int t = 0;
        for (int i = 0; i < n;) {
          int k = i + 1;
          while (k < n && d[k] == d[i]) ++k;
          int sh = (r == 0) ? 32768 : int(rng() & 65535u);
          for (int j = i; j < k; ++j) {
            int ph = ((j - i) * 65536 + sh) / (k - i);
            for (int c = 0; c < 3; ++c)
              ev[t++] = {(ph + c * 65536) * d[j], j};
          }
          i = k;
        }
        std::sort(ev.begin(), ev.begin() + T,
                  [](const Event &a, const Event &b) {
                    return a.when == b.when ? a.job < b.job : a.when < b.when;
                  });
        for (int day = 0; day < T; ++day) {
          int j = ev[day].job;
          w[day] = static_cast<uint8_t>(j);
          pos[j][cnt[j]++] = day + 1;
        }
      }
      auto task_cost = [&](int j, const array<int, 3> &p) {
        return max(0, p[0] - d[j]) + max(0, p[1] - p[0] - d[j]) +
               max(0, p[2] - p[1] - d[j]);
      };
      int total_cost = 0;
      for (int j = 0; j < n; ++j) total_cost += task_cost(j, pos[j]);
      if (total_cost == 0 && certify(d, w)) return true;

      for (int step = 0; step < max_steps && total_cost > 0; ++step) {
        if ((step == 250 && total_cost > 10) ||
            (step == 600 && total_cost > 5))
          break;
        int bj = -1, start = int(rng() % uint32_t(n));
        for (int off = 0; off < n; ++off) {
          int j = (start + off) % n;
          if (task_cost(j, pos[j]) > 0) {
            bj = j;
            break;
          }
        }
        const auto &p = pos[bj];
        int v0 = max(0, p[0] - d[bj]), v1 = max(0, p[1] - p[0] - d[bj]);
        int which = (v0 > 0)   ? 0
                    : (v1 > 0) ? ((rng() & 1u) ? 1 : 0)
                               : ((rng() & 1u) ? 2 : 1);
        int day1 = p[which], lo = 1, hi = T;
        if (which == 0) {
          lo = max(1, p[1] - d[bj]);
          hi = min(d[bj], p[1] - 1);
        } else if (which == 1) {
          lo = max(p[0] + 1, p[2] - d[bj]);
          hi = min(p[0] + d[bj], p[2] - 1);
        } else {
          lo = p[1] + 1;
          hi = min(T, p[1] + d[bj]);
        }
        if (lo > hi) {
          lo = 1;
          hi = T;
        }

        int best_delta = 1000000, best_day2 = -1;
        int old_bj = task_cost(bj, p);
        for (int tr = 0; tr < 24; ++tr) {
          int day2 = (tr < 16)
                         ? (lo + int(rng() % uint32_t(hi - lo + 1)))
                         : (1 + int(rng() % uint32_t(T)));
          int j2 = w[day2 - 1];
          if (j2 == bj) continue;
          array<int, 3> np1 = p, np2 = pos[j2];
          np1[which] = day2;
          sort3(np1);
          for (int c = 0; c < 3; ++c)
            if (np2[c] == day2) {
              np2[c] = day1;
              break;
            }
          sort3(np2);
          int delta = (task_cost(bj, np1) + task_cost(j2, np2)) -
                      (old_bj + task_cost(j2, pos[j2]));
          if (delta < best_delta) {
            best_delta = delta;
            best_day2 = day2;
            if (total_cost + delta == 0) break;
          }
        }
        if (best_day2 != -1 && (best_delta <= 0 || (rng() & 7u) == 0)) {
          int j2 = w[best_day2 - 1];
          total_cost += best_delta;
          std::swap(w[day1 - 1], w[best_day2 - 1]);
          pos[bj][which] = best_day2;
          sort3(pos[bj]);
          for (int c = 0; c < 3; ++c)
            if (pos[j2][c] == best_day2) {
              pos[j2][c] = day1;
              break;
            }
          sort3(pos[j2]);
        }
      }
      if (total_cost == 0) {
        auto max_gap = [](const array<int, 3> &p) {
          return max({p[0], p[1] - p[0], p[2] - p[1]});
        };
        for (int polish = 0; polish < 3 * T; ++polish) {
          int j1 = polish % n;
          const auto &p1 = pos[j1];
          int g1 = max_gap(p1);
          int which = (p1[0] == g1) ? 0 : (p1[1] - p1[0] == g1) ? 1 : 2;
          int day1 = p1[which];
          int day2 =
              (which == 0)   ? max(1, day1 - 1 - int(rng() % 4u))
              : (which == 2) ? max(p1[1] + 1, day1 - 1 - int(rng() % 4u))
                             : ((p1[1] - p1[0] > p1[2] - p1[1])
                                    ? max(p1[0] + 1, day1 - 1 - int(rng() % 3u))
                                    : min(p1[2] - 1, day1 + 1 + int(rng() % 3u)));
          int j2 = w[day2 - 1];
          if (j2 == j1) continue;
          array<int, 3> np1 = p1, np2 = pos[j2];
          np1[which] = day2;
          sort3(np1);
          for (int c = 0; c < 3; ++c)
            if (np2[c] == day2) {
              np2[c] = day1;
              break;
            }
          sort3(np2);
          if (max_gap(np1) <= d[j1] && max_gap(np2) <= d[j2] &&
              max_gap(np1) + max_gap(np2) < g1 + max_gap(pos[j2])) {
            std::swap(w[day1 - 1], w[day2 - 1]);
            pos[j1] = np1;
            pos[j2] = np2;
          }
        }
        if (certify(d, w)) return true;
      }
    }
    return false;
  }

  bool search_word(const Deadlines &d, int limit, int mode) {
    ++cache_counts.dfs;
    Word word{};
    Deadlines last{}, count{};
    const bool fifo_sym = (d[0] >= 9);
    auto go = [&](auto &&self, int day) -> bool {
      if (day == 3 * n + 1) return certify(d, word);
      if (--limit < 0) return false;
      array<int, MAX_DAY + 1> due_count{};
      int forced = -1;
      for (int j = 0; j < n; ++j)
        if (count[j] < 3) {
          int due = last[j] + d[j];
          if (due < day) return false;
          if (fifo_sym && due == day) {
            if (forced != -1) return false;
            forced = j;
          }
          for (int c = count[j]; c < 3 && due <= 3 * n; ++c, due += d[j])
            ++due_count[due];
        }
      int need = 0, tight = 3 * n + MAX_DAY + 1;
      for (int t = day; t <= 3 * n; ++t) {
        need += due_count[t];
        if (need > t - day + 1) return false;
        if (need == t - day + 1) {
          tight = t;
          break;
        }
      }
      if (forced != -1) {
        int old = last[forced];
        ++count[forced];
        last[forced] = day;
        word[day - 1] = static_cast<uint8_t>(forced);
        if (self(self, day + 1)) return true;
        --count[forced];
        last[forced] = old;
        return false;
      }
      array<std::pair<int, int>, MAX_N> cand;
      int k = 0;
      for (int j = 0; j < n; ++j)
        if (count[j] < 3 && last[j] + d[j] <= tight) {
          if (!fifo_sym) {
            if (j && count[j] == 0 && count[j - 1] == 0 && d[j] == d[j - 1])
              continue;
          } else {
            // Exact FIFO dominance within identical (deadline, visit_count).
            bool dom = false;
            for (int r = j - 1; r >= 0 && d[r] == d[j]; --r)
              if (count[r] == count[j] && last[r] <= last[j]) {
                dom = true;
                break;
              }
            if (!dom)
              for (int r = j + 1; r < n && d[r] == d[j]; ++r)
                if (count[r] == count[j] && last[r] < last[j]) {
                  dom = true;
                  break;
                }
            if (dom) continue;
          }
          int due = last[j] + d[j], slope = mode % 4, w = mode / 4;
          int rank = (w & 1) ? j : -j;
          int key = 512 * due + ((slope == 1)   ? -200 * d[j]
                                 : (slope == 2) ? 128 * d[j]
                                 : (slope == 3) ? 150 * count[j] * d[j]
                                                : d[j]);
          if (w & 2) key += 96 * count[j] * d[j];
          cand[k++] = {key + rank, j};
        }
      std::sort(cand.begin(), cand.begin() + k);
      for (int h = 0; h < k && limit > 0; ++h) {
        int j = cand[h].second, old = last[j];
        ++count[j];
        last[j] = day;
        word[day - 1] = static_cast<uint8_t>(j);
        if (self(self, day + 1)) return true;
        --count[j];
        last[j] = old;
      }
      return false;
    };
    return go(go, 1);
  }

  // Cut after i tasks. A suffix with virtual deadlines d-3i and density at
  // most one can follow a 3i-day prefix. Convex chords for x/(1-3ix) have
  // nonincreasing slopes as the sorted deadline intervals increase.
  bool suffix_fits(const Deadlines &l, const Deadlines &u, int i, int floor,
                   int64_t spare) const {
    int shift = 3 * i;
    if (floor <= shift) return false;
    int64_t total = 0;
    for (int j = i; j < n; ++j) {
      int a = max(l[j], floor), b = u[j];
      if (a > b) return true;
      int64_t capacity_lower = down[a] - up[b];
      if (a == b)
        total += up[b - shift];
      else if (spare >= capacity_lower) {
        total += up[a - shift];
        spare -= max<int64_t>(0, capacity_lower);
      } else {
        int64_t denom = int64_t(a - shift) * int64_t(b - shift);
        total += up[b - shift] +
                 int64_t((__int128(spare) * a * b + denom - 1) / denom);
        spare = 0;
      }
      if (total > Q) return false;
    }
    return true;
  }

  bool covered_dual(const Deadlines &l, const Deadlines &u) const {
    if (!branch_duals) return false;
    for (const auto &t : branch_duals->duals) {
      int64_t cost = 0;
      for (int j = 2; j < n; ++j) cost += t.upper[l[j]][u[j]];
      if (cost <= t.budget) return true;
    }
    if (l[0] >= 9 && n >= 4 && l[2] <= 3 * l[0]) {
      const auto &t3 = branch_duals->dual3[l[2]];
      for (const auto &t : t3) {
        int64_t num = t.budget;
        int64_t budget =
            8 * Q - num * (Q - down[l[0]] - down[l[1]] - down[u[2]]);
        int64_t cost = 0;
        for (int j = 3; j < n; ++j) cost += t.upper[l[j]][u[j]];
        if (cost <= budget) return true;
      }
    }
    return false;
  }

  // Retiring-column reinsertion criterion (notes/counterexamples/retiring_column_reduction.md).
  bool covered_reinsertion(const Deadlines &l, const Deadlines &u) const {
    int T = 3 * (n - 1);
    for (int i = 0; i < n; ++i) {
      if (l[i] != u[i]) continue;
      if (i > 0 && l[i - 1] == u[i - 1] && l[i] == l[i - 1]) continue;
      int D = l[i], limit = D - 1;
      int64_t bad = 0;
      auto eval_pt = [&](int e) -> int {
        int p = min(3, e / D);
        if (p >= 3) return 0;
        int s = e - p * D;
        if (s <= 0) return 0;
        int mult = min(3 - p, T / (e - p));
        return mult * s;
      };
      for (int j = 0; j < n && bad < limit; ++j) {
        if (j == i) continue;
        int lo = l[j], hi = u[j];
        if (lo >= 3 * D) continue;
        int best = eval_pt(min(hi, 3 * D - 1));
        int cands[] = {lo,        hi,        D - 1,     2 * D - 1, 3 * D - 1,
                       T / 3,     T / 2,     T / 3 + 1, T / 2 + 1, T / 2 + 2};
        for (int c : cands)
          if (c >= lo && c <= hi) best = max(best, eval_pt(c));
        bad += best;
      }
      if (bad < limit) return true;
    }
    return false;
  }

  bool structurally_feasible(const Deadlines &l, const Deadlines &u) const {
    // Keep exact historical baselines for minima 6, 7 and 8.
    if (l[0] < 7) return false;
    if (l[0] >= 9) {
      // notes/fixed_count/second_minimum.md#second-construction, two_long_deadlines.md,
      // one_fast_one_slow.md, upper_deadline.md, width_four.md.
      if (l[1] >= n - 1 || (n >= 3 && u[n - 3] <= n - 1) ||
          (n >= 2 && u[n - 2] <= n) || u[n - 1] <= n + 1 ||
          u[n - 1] - l[0] <= 4)
        return true;
    }
    if (covered_dual(l, u)) return true;
    for (int j = 0; j < n; ++j)
      if (l[j] == u[j]) {
        int k = j + 1;
        while (k < n && u[k] == l[j]) ++k;
        // Six exceptional tasks or at most four vacant columns.
        if (k - j >= n - 6 || k - j >= l[j] - 4) return true;
        j = k - 1;
      }
    if (l[0] >= 9 && covered_reinsertion(l, u)) return true;
    // Reserve p,2p,3p for one fixed task.
    for (int i = 0; i < n; ++i) {
      if (l[i] != u[i]) {
        if (l[0] < 9) break;
        continue;
      }
      if (l[0] >= 9 && i > 0 && l[i - 1] == u[i - 1] && l[i] == l[i - 1])
        continue;
      int p = l[i];
      int64_t extra = 0;
      for (int j = 0; j < n && extra <= down[p]; ++j)
        if (i != j) {
          int64_t gain = 0;
          for (int t : {l[j], p + 1, 2 * p + 1})
            if (t >= l[j] && t <= u[j]) {
              int h = min(3, (t + p - 1) / p);
              gain = max(gain, up[t - h] - down[t]);
            }
          extra += gain;
        }
      if (extra <= down[p]) return true;
    }
    return false;
  }

  void check_box(Deadlines l, Deadlines u) {
    if (box_limit && counts.boxes >= box_limit) throw BoxLimit{};
    if (counts.boxes == INT64_MAX)
      throw std::overflow_error("box counter overflow");
    ++counts.boxes;

    if (l[0] >= 9) {
      // Boundary & multiplicity domain propagation (notes/fixed_count/two_long_deadlines.md,
      // one_fast_one_slow.md, upper_deadline.md, width_four.md,
      // six_exceptional_tasks.md, deficiency_four.md).
      if (n >= 4) {
        l[n - 3] = max(l[n - 3], n);
        l[n - 2] = max(l[n - 2], n + 1);
        l[n - 1] = max({l[n - 1], n + 2, l[0] + 5});
        u[1] = min(u[1], n - 2);
      }
      for (int r = 0; r < n; ++r) {
        int D = l[r], m = min(D - 5, n - 7);
        if (m <= 0) {
          ++counts.structural;
          return;
        }
        if (r + m < n && l[r + m] <= D) l[r + m] = D + 1;
        if (r > 0 && l[r] < l[r - 1]) l[r] = l[r - 1];
      }
      for (int s = n - 1; s >= 0; --s) {
        int D = u[s], m = min(D - 5, n - 7);
        if (m <= 0) {
          ++counts.structural;
          return;
        }
        if (s - m >= 0 && u[s - m] >= D) u[s - m] = D - 1;
        if (s + 1 < n && u[s] > u[s + 1]) u[s] = u[s + 1];
      }
      for (int j = 0; j < n; ++j)
        if (l[j] > u[j]) {
          ++counts.structural;
          return;
        }
    }

    int64_t prefix[MAX_N + 1] = {};
    for (int j = 0; j < n; ++j) {
      if (l[j] > u[j]) {
        ++counts.empty;
        return;
      }
      prefix[j + 1] = prefix[j] + down[u[j]];
    }
    // In a globally least counterexample R_{i+1} > R_i(1+1/(3i)).
    if (l[0] >= 8) {
      for (int i = 1; i <= n; ++i)
        if (prefix[i] > prefix_bound[i]) {
          ++counts.empty;
          return;
        }
      for (int i = 1; i < n; ++i)
        if (int64_t{l[i]} * prefix[i] >= int64_t{3 * i} * Q) {
          ++counts.cuts;
          return;
        }
      if (l[0] >= 9) {
        bool changed = false;
        for (int i = 1; i < n; ++i)
          if (prefix[i] > 0) {
            int64_t cap = (int64_t{3 * i} * Q - 1) / prefix[i];
            if (cap < l[i]) {
              ++counts.cuts;
              return;
            }
            if (cap < u[i]) {
              u[i] = static_cast<int>(cap);
              changed = true;
            }
          }
        if (changed) {
          for (int j = n - 2; j >= 0; --j)
            if (u[j] > u[j + 1]) {
              u[j] = u[j + 1];
              if (u[j] < l[j]) {
                ++counts.cuts;
                return;
              }
            }
          for (int j = 0; j < n; ++j) prefix[j + 1] = prefix[j] + down[u[j]];
          for (int i = 1; i <= n; ++i)
            if (prefix[i] > prefix_bound[i]) {
              ++counts.empty;
              return;
            }
        }
      }
    }
    int64_t spare = Q - prefix[n];
    if (spare < 0) {
      ++counts.empty;
      return;
    }
    for (int j = 2; j < n; ++j) {
      int a = max(l[j], l[j - 1]), b = u[j];
      while (a < b) {
        int m = (a + b) / 2;
        int k = std::upper_bound(u.begin(), u.begin() + j + 1, m) - u.begin();
        int64_t needed =
            (j + 1 - k) * (down[m] - 1) - (prefix[j + 1] - prefix[k]);
        int64_t allowed = spare;
        if (l[0] >= 8)
          allowed = min(allowed, prefix_bound[j + 1] - prefix[j + 1]);
        if (needed > allowed)
          a = m + 1;
        else
          b = m;
      }
      l[j] = a;
    }
    if (l[0] >= 9) {
      for (int r = 0; r < n; ++r) {
        int D = l[r], m = min(D - 5, n - 7);
        if (r + m < n && l[r + m] <= D) l[r + m] = D + 1;
        if (r > 0 && l[r] < l[r - 1]) l[r] = l[r - 1];
        if (l[r] > u[r]) {
          ++counts.structural;
          return;
        }
      }
    }
    for (int i = 1; i < n; ++i)
      if (suffix_fits(l, u, i, l[i], spare)) {
        ++counts.cuts;
        return;
      }
    if (structurally_feasible(l, u)) {
      ++counts.structural;
      return;
    }
    if (cached(l)) {
      ++counts.words;
      return;
    }
    // First try a contiguous triple for each prefix task, then three rounds.
    Word trial{};
    for (int head = 0; head < n; ++head) {
      if (head && 3 * head - 2 > l[head - 1]) break;
      for (int day = 0; day < 3 * n; ++day)
        trial[day] = static_cast<uint8_t>(
            day < 3 * head ? day / 3 : head + (day - 3 * head) % (n - head));
      if (certify(l, trial)) {
        ++counts.words;
        return;
      }
    }
    // Skip slow word proposals on visibly impossible lower-corner vectors.
    bool impossible = false;
    int64_t rho_l = 0;
    if (l[0] < 9) {
      for (int i = 0; i < n && !impossible; ++i) {
        int t = l[i], demand = 0;
        for (int j = 0; j < n; ++j) demand += min(3, t / l[j]);
        impossible = demand > t;
      }
      if (!impossible && early_deadlines(l)) {
        ++counts.words;
        return;
      }
    } else {
      array<int, MAX_DAY + 1> due{};
      for (int j = 0; j < n; ++j) {
        rho_l += up[l[j]];
        if (l[j] <= 3 * n) ++due[l[j]];
        if (2 * l[j] <= 3 * n) ++due[2 * l[j]];
        if (3 * l[j] <= 3 * n) ++due[3 * l[j]];
      }
      int acc = 0;
      for (int t = 1; t <= 3 * n; ++t) {
        acc += due[t];
        if (acc > t) {
          impossible = true;
          break;
        }
      }
      if (!impossible && (rho_l <= Q + Q / 12 || near_idx >= 0)) {
        if (rho_l <= Q + Q / 40 && early_deadlines(l)) {
          ++counts.words;
          return;
        }
        int restarts =
            (rho_l <= Q + Q / 30) ? 3 : (rho_l <= Q + Q / 16) ? 2 : 1;
        int steps =
            (rho_l <= Q + Q / 30) ? 5000 : (rho_l <= Q + Q / 16) ? 2200 : 1000;
        if (local_words(l, restarts, steps)) {
          ++counts.words;
          return;
        }
      }
    }

    int idx = 2;
    for (int j = 3; j < n; ++j)
      if (down[l[j]] - down[u[j]] > down[l[idx]] - down[u[idx]]) idx = j;
    if (l[idx] == u[idx]) {
      for (const auto &w : extra_words[n])
        if (certify(l, w)) {
          ++counts.words;
          return;
        }
      if (clock_words(l, 128)) {
        ++counts.words;
        return;
      }
      if (l[0] >= 9 && local_words(l, 16, 40000)) {
        ++counts.words;
        return;
      }
      for (int mode = 0; mode < 16; ++mode)
        if (search_word(l, 3000, mode)) {
          ++counts.words;
          return;
        }
      if (clock_words(l, 12000)) {
        ++counts.words;
        return;
      }
      for (int mode = 0; mode < 16; ++mode)
        if (search_word(l, 120000, mode)) {
          ++counts.words;
          return;
        }
      if (l[0] >= 9 && local_words(l, 64, 200000)) {
        ++counts.words;
        return;
      }
      std::cerr << "Uncovered singleton:";
      for (int j = 0; j < n; ++j) std::cerr << " " << l[j];
      std::cerr << "\n";
      throw NoCertificate{};
    }
    int mid = 2 * l[idx] * u[idx] / (l[idx] + u[idx]);
    Deadlines left = u, right = l;
    for (int j = 0; j <= idx; ++j) left[j] = min(left[j], mid);
    for (int j = idx; j < n; ++j) right[j] = max(right[j], mid + 1);
    check_box(l, left);
    check_box(right, u);
  }

  void check_size(int minimum, int second) {
    prefix_bound[n] = Q;
    for (int i = n - 1; i >= 1; --i)
      prefix_bound[i] = ceiling(prefix_bound[i + 1] * (3 * i), 3 * i + 1);
    Deadlines low{}, high{};
    low[0] = high[0] = minimum;
    low[1] = high[1] = second;
    // The prefix + three rounds construction gives d_j <= n+2j-3
    // for one-based indices j: see notes/small_minima/minimum_five.md.
    for (int j = 2; j < n; ++j) {
      low[j] = second;
      high[j] = n + 2 * (j + 1) - 3;
    }
    int64_t spare = Q;
    for (int j = 0; j < n; ++j) spare -= down[high[j]];
    if (spare < 0) return;
    for (int j = 2; j < n; ++j) {
      int a = low[j], b = high[j] + 1;
      while (a < b) {
        int m = (a + b) / 2;
        bool covered = suffix_fits(low, high, j, m, spare);
        if (!covered && minimum >= 7) {
          Deadlines raised = low;
          for (int t = j; t < n; ++t) raised[t] = max(raised[t], m);
          covered = covered_dual(raised, high);
        }
        if (covered)
          b = m;
        else
          a = m + 1;
      }
      int cap = a - 1;
      if (cap < low[j]) return;
      for (int k = j; k >= 0 && high[k] > cap; --k) {
        spare += down[high[k]] - down[cap];
        high[k] = cap;
      }
      if (spare < 0) return;
    }
    check_box(low, high);
  }
};

// Exact integer floor of ((7 + 3*sqrt(5))/2) * minimum (notes/density_bounds/three_date_span.md).
int global_max_n(int minimum) {
  int bound = 0;
  while ((2 * (bound + 1) - 7 * minimum) <= 0 ||
         int64_t(2 * (bound + 1) - 7 * minimum) *
                 (2 * (bound + 1) - 7 * minimum) <
             45LL * minimum * minimum)
    ++bound;
  return bound;
}

int main(int argc, char **argv) {
  if (argc != 2 && argc != 4 && argc != 6 && argc != 7) {
    std::cerr << "Usage: check-least MINIMUM [FIRST_SECOND LAST_SECOND "
                 "[FIRST_N LAST_N [BOX_LIMIT]]]\n";
    return 2;
  }
  int minimum = std::stoi(argv[1]);
  if (minimum < 6 || minimum > 16) return 2;
  cache_capacity = (minimum <= 8) ? 1024 : 8192;
  int first = argc >= 4 ? std::stoi(argv[2]) : minimum,
      last = argc >= 4 ? std::stoi(argv[3]) : 3 * minimum - 1;
  if (first < minimum || first > last || last >= 3 * minimum) return 2;
  const int bound = global_max_n(minimum);
  if (bound > MAX_N) return 2;
  const int first_n = argc >= 6 ? std::stoi(argv[4]) : minimum + 2;
  const int last_n = argc >= 6 ? std::stoi(argv[5]) : bound;
  box_limit = argc == 7 ? std::stoll(argv[6]) : 0;
  if (first_n < minimum + 2 || last_n > bound || first_n > last_n ||
      box_limit < 0)
    return 2;
  if (const char *v = std::getenv("CHECK_LEAST_CACHE")) {
    cache_capacity = std::stoi(v);
    if (cache_capacity < 0 || cache_capacity > 100000) return 2;
  }
  int jobs = 1;
  if (const char *v = std::getenv("CHECK_LEAST_JOBS")) {
    jobs = std::stoi(v);
    if (jobs < 1 || jobs > 256) return 2;
  }
  std::ofstream dump_words;
  bool has_dump = false;
  if (const char *path = std::getenv("CHECK_LEAST_DUMP_WORDS")) {
    dump_words.open(path, std::ios::app);
    if (!dump_words) throw std::runtime_error("cannot open word dump");
    has_dump = true;
  }
  load_words();
  for (int d = 1; d <= MAX_DAY; ++d) {
    down[d] = Q / d;
    up[d] = ceiling(Q, d);
  }

  bool all_verified = true;
  for (int second = first; second <= last; ++second) {
    BranchDuals bduals;
    if (minimum >= 7) build_branch_duals(minimum, second, bduals);
    const int n_start = max(second + 2, first_n);
    const int count_n = max(0, last_n - n_start + 1);

    struct PairResult {
      int n = 0;
      bool ok = true;
      std::string line;
      std::vector<Word> dumped;
    };
    std::vector<PairResult> results(count_n);
    std::atomic<int> next_idx{0};

    auto run_worker = [&]() {
      Solver solver;
      solver.branch_duals = (minimum >= 7) ? &bduals : nullptr;
      solver.record_dump = has_dump;
      while (true) {
        int idx = next_idx.fetch_add(1);
        if (idx >= count_n) break;
        int cur_n = n_start + idx;
        solver.n = cur_n;
        solver.counts = {};
        solver.cache_counts = {};
        solver.frontier.clear();
        solver.dumped_words.clear();
        auto start = std::chrono::steady_clock::now();
        if (cache_capacity)
          for (const auto &w : extra_words[cur_n]) solver.remember(w);
        const char *status = "verified";
        bool ok = true;
        try {
          solver.check_size(minimum, second);
        } catch (const BoxLimit &) {
          status = "box_limit";
          ok = false;
        } catch (const NoCertificate &) {
          status = "no_certificate";
          ok = false;
        }
        auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(
                      std::chrono::steady_clock::now() - start)
                      .count();
        std::ostringstream oss;
        oss << "a=" << minimum << " second=" << second << " n=" << cur_n
            << " boxes=" << solver.counts.boxes
            << " words=" << solver.counts.words
            << " splits=" << solver.counts.cuts
            << " empty=" << solver.counts.empty
            << " structural=" << solver.counts.structural
            << " cache_hits=" << solver.cache_counts.hits
            << " cache_probes=" << solver.cache_counts.probes
            << " cache_inserts=" << solver.cache_counts.inserts
            << " cache_dominated=" << solver.cache_counts.dominated
            << " cache_evictions=" << solver.cache_counts.evictions
            << " cache_peak=" << solver.cache_counts.peak
            << " edf=" << solver.cache_counts.edf
            << " clock=" << solver.cache_counts.clock
            << " dfs=" << solver.cache_counts.dfs << " ms=" << ms << " "
            << status << "\n";
        results[idx].n = cur_n;
        results[idx].ok = ok;
        results[idx].line = std::move(oss.str());
        if (has_dump) results[idx].dumped = std::move(solver.dumped_words);
      }
    };

    if (jobs <= 1 || count_n <= 1) {
      run_worker();
    } else {
      int wcnt = min(jobs, count_n);
      std::vector<std::thread> pool;
      pool.reserve(wcnt);
      for (int t = 0; t < wcnt; ++t) pool.emplace_back(run_worker);
      for (auto &th : pool) th.join();
    }

    bool branch_verified = true;
    int finished = 0;
    for (int idx = 0; idx < count_n; ++idx) {
      std::cout << results[idx].line << std::flush;
      if (results[idx].ok)
        ++finished;
      else
        branch_verified = false;
      if (has_dump) {
        int cur_n = results[idx].n;
        for (const auto &w : results[idx].dumped) {
          dump_words << cur_n;
          for (int i = 0; i < 3 * cur_n; ++i)
            dump_words << ' ' << int(w[i]);
          dump_words << '\n';
        }
      }
    }
    const bool full_branch =
        branch_verified && first_n <= second + 2 && last_n == bound;
    std::cout << "a=" << minimum << " second=" << second
              << " sizes_verified=" << finished << " "
              << (full_branch       ? "branch_verified"
                  : branch_verified ? "range_verified"
                                    : "incomplete")
              << "\n"
              << std::flush;
    all_verified &= branch_verified;
  }
  return all_verified ? 0 : 1;
}
