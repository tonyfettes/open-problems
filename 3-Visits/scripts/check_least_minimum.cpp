// Rule out requested subranges of minima 6, 7 and 8 in a global
// minimum-task counterexample to density-one 3-Visits. Run from 3-Visits:
//   c++ -O3 -std=c++17 scripts/check_least_minimum.cpp -o /tmp/check-least
//   /tmp/check-least 6
// Optional second-deadline range: /tmp/check-least 8 8 23
// Optional task-count range: /tmp/check-least 8 8 23 10 54
// Optional per-size box budget (0 = unlimited), after the task-count range.
// CHECK_LEAST_WORDS may name a file of additional word proposals.
// CHECK_LEAST_CACHE=0 disables the Pareto cache; default 1024 entries per size.
// CHECK_LEAST_DUMP_WORDS optionally appends canonical certificates to a file.
//
// Global minimality supplies a schedule for every smaller density-one
// instance, including a suffix whose deadlines have been tightened below the
// original minimum. See notes/three_date_span.md and notes/minimum_five.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <vector>
#include <chrono>
#include <iostream>
#include <stdexcept>
#include <string>
using std::array;
using std::int64_t;
using std::max;
using std::min;

constexpr int MAX_N = 54;
constexpr int MAX_DAY = 3 * MAX_N;
using Deadlines = array<int, MAX_N>;
using Word = array<int, MAX_DAY>;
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
    for (int i = 0; i < 3 * size; ++i)
      if (!(in >> w[i]) || w[i] < 0 || w[i] >= size)
        throw std::runtime_error("bad word label");
    extra_words[size].push_back(w);
  }
  if (!in.eof()) throw std::runtime_error("bad word file");
}

int n;
struct Counts {
  int64_t boxes = 0, words = 0, cuts = 0, empty = 0, structural = 0;
};
Counts counts;
int64_t box_limit = 0;
struct BoxLimit {};
struct NoCertificate {};

// All estimates are integers in units of 1/Q. Over the supported range the
// largest numerator in a chord evaluation is Q * MAX_DAY^2 + MAX_DAY^2.
// Prefix sums and needed masses are at most MAX_N * Q in magnitude.
constexpr int64_t Q = int64_t{1} << 44;
static_assert(Q < INT64_MAX / (MAX_DAY * MAX_DAY + 1));
static_assert(Q < INT64_MAX / (2 * MAX_N));
static_assert(Q < INT64_MAX / (MAX_N * MAX_DAY + 1));
// Event sort keys and all integer day arithmetic fit in signed int.
static_assert(int64_t{3} * 65536 * MAX_DAY <= INT32_MAX);
static_assert(int64_t{2} * MAX_DAY * MAX_DAY <= INT32_MAX);
static_assert(int64_t{2} * MAX_DAY * 1024 + 8 * MAX_N <= INT32_MAX);
int64_t down[MAX_DAY + 1], up[MAX_DAY + 1];
int64_t prefix_bound[MAX_N + 1];
int64_t ceiling(int64_t a, int64_t b) { return (a + b - 1) / b; }

bool valid(const Deadlines &d, const Word &word) {
  Deadlines cnt{}, last{};
  for (int day = 1; day <= 3 * n; ++day) {
    int job = word[day - 1];
    if (job < 0 || job >= n || ++cnt[job] > 3 || day - last[job] > d[job])
      return false;
    last[job] = day;
  }
  return true;
}

// Each cached profile has a canonical word, relabelled by increasing maximum gap.
struct Certificate {
  array<uint8_t, MAX_N> req{};
  Word word{};
  int sum = 0;
};
static_assert(MAX_DAY <= UINT8_MAX);
int cache_capacity = 1024;
std::vector<Certificate> frontier;
std::ofstream dump_words;
struct CacheCounts {
  uint64_t hits=0, probes=0, inserts=0, dominated=0, evictions=0, peak=0,
           edf=0, clock=0, dfs=0;
};
CacheCounts cache_counts;
Certificate canonicalize(const Word &w) {
  Deadlines count{}, last{}, req{};
  for (int day=1; day<=3*n; ++day) {
    int j=w[day-1];
    if (j<0 || j>=n || ++count[j]>3) throw std::runtime_error("invalid cached word");
    req[j]=max(req[j],day-last[j]);
    last[j]=day;
  }
  array<std::pair<int,int>, MAX_N> order{};
  for (int j=0; j<n; ++j) {
    if (count[j]!=3) throw std::runtime_error("invalid cached multiplicity");
    order[j]={req[j],j};
  }
  std::sort(order.begin(),order.begin()+n);
  Certificate c;
  Deadlines rank{},d{};
  for (int j=0; j<n; ++j) {
    c.req[j]=d[j]=order[j].first;
    c.sum+=d[j];
    rank[order[j].second]=j;
  }
  for (int day=0; day<3*n; ++day) c.word[day]=rank[w[day]];
  if (!valid(d,c.word)) throw std::runtime_error("canonical replay failed");
  return c;
}
// Eviction only loses an optional speedup, never a search obligation.
bool dominates(const Certificate &a,const Certificate &b) {
  if (a.sum>b.sum || a.req[n-1]>b.req[n-1] || a.req[0]>b.req[0]) return false;
  for (int j=0; j<n; ++j) if (a.req[j]>b.req[j]) return false;
  return true;
}
void remember(const Word &w) {
  if (!cache_capacity) return;
  Certificate c=canonicalize(w);
  for (const auto &old:frontier)
    if (dominates(old,c)) { ++cache_counts.dominated; return; }
  frontier.erase(std::remove_if(frontier.begin(),frontier.end(),
    [&](const Certificate &old){return dominates(c,old);}),frontier.end());
  if (int(frontier.size())>=cache_capacity) {
    frontier.erase(frontier.begin());
    ++cache_counts.evictions;
  }
  frontier.push_back(c);
  ++cache_counts.inserts;
  cache_counts.peak=max(cache_counts.peak,uint64_t(frontier.size()));
  if (dump_words.is_open()) {
    dump_words << n;
    for (int i=0;i<3*n;++i) dump_words << ' ' << c.word[i];
    dump_words << '\n';
  }
}
bool cached(const Deadlines &d) {
  if (!cache_capacity || frontier.empty()) return false;
  ++cache_counts.probes;
  int sum=0;
  for(int j=0;j<n;++j) sum+=d[j];
  // DFS visits nearby corners consecutively; try recent words first.
  for(auto it=frontier.rbegin();it!=frontier.rend();++it) {
    const auto &c=*it;
    if(c.sum>sum || c.req[n-1]>d[n-1] || c.req[0]>d[0]) continue;
    int j=0;
    while(j<n && c.req[j]<=d[j]) ++j;
    if(j==n) {
      if(!valid(d,c.word)) throw std::runtime_error("cache replay failed");
      ++cache_counts.hits;
      return true;
    }
  }
  return false;
}
bool certify(const Deadlines &d,const Word &w) {
  if(!valid(d,w)) return false;
  remember(w);
  return true;
}

bool early_deadlines(const Deadlines &d) {
  ++cache_counts.edf;
  Word word{};
  for (int head = 0; head <= min(4, n); ++head) {
    if (head && 3 * head - 2 > d[head - 1])
      break;
    for (int j = 0; j < 3 * head; ++j)
      word[j] = j / 3;
    for (int mode = 0; mode < 4; ++mode) {
      Deadlines cnt{}, last{};
      for (int day = 3 * head + 1; day <= 3 * n; ++day) {
        int winner = -1, best = 100000000;
        for (int j = head; j < n; ++j) {
          if (cnt[j] == 3)
            continue;
          int rank = (mode & 2) ? j : -j, remaining = (3 - cnt[j]) * (n + 1);
          int tie = (mode & 1) ? 5 * rank - remaining : rank + remaining;
          int cost = (last[j] + d[j]) * 1024 + tie;
          if (cost < best) {
            best = cost;
            winner = j;
          }
        }
        if (last[winner] + d[winner] < day)
          break;
        word[day - 1] = winner;
        last[winner] = day;
        ++cnt[winner];
        if (day == 3 * n && certify(d, word))
          return true;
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
      while (k < n && d[k] == d[i])
        ++k;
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
      word[day] = events[day].job;
    if (certify(d, word))
      return true;
  }
  return false;
}

bool search_word(const Deadlines &d, int limit, int mode) {
  ++cache_counts.dfs;
  Word word{};
  Deadlines last{}, count{};
  auto go = [&](auto &&self, int day) -> bool {
    if (day == 3 * n + 1)
      return certify(d, word);
    if (--limit < 0)
      return false;
    array<int, MAX_DAY + 1> due_count{};
    for (int j = 0; j < n; ++j)
      if (count[j] < 3) {
        int due = last[j] + d[j];
        if (due < day)
          return false;
        for (int c = count[j]; c < 3 && due <= 3 * n; ++c, due += d[j])
          ++due_count[due];
      }
    int need = 0, tight = 3 * n + MAX_DAY + 1;
    for (int t = day; t <= 3 * n; ++t) {
      need += due_count[t];
      if (need > t - day + 1)
        return false;
      if (need == t - day + 1) {
        tight = t;
        break;
      }
    }
    array<std::pair<int, int>, MAX_N> cand;
    int k = 0;
    for (int j = 0; j < n; ++j)
      if (count[j] < 3 && last[j] + d[j] <= tight) {
        if (j && count[j] == 0 && count[j - 1] == 0 && d[j] == d[j - 1])
          continue;
        int due = last[j] + d[j], slope = mode % 4, w = mode / 4;
        int rank = (w & 1) ? j : -j;
        int key = 512 * due + ((slope == 1)   ? -200 * d[j]
                               : (slope == 2) ? 128 * d[j]
                               : (slope == 3) ? 150 * count[j] * d[j]
                                              : d[j]);
        if (w & 2)
          key += 96 * count[j] * d[j];
        cand[k++] = {key + rank, j};
      }
    std::sort(cand.begin(), cand.begin() + k);
    for (int h = 0; h < k && limit > 0; ++h) {
      int j = cand[h].second, old = last[j];
      ++count[j];
      last[j] = day;
      word[day - 1] = j;
      if (self(self, day + 1))
        return true;
      --count[j];
      last[j] = old;
    }
    return false;
  };
  return go(go, 1);
}

// Cut after i tasks. A suffix with virtual deadlines d-3i and density at
// most one can follow a 3i-day prefix. Convex chords for x/(1-3ix) have
// nonincreasing slopes as the sorted deadline intervals increase. Fill
// their reciprocal capacities in index order. Every rounding below enlarges
// the upper bound: the starting spare is rounded up, full intervals charge
// at most their true reciprocal capacity, endpoint costs are rounded up,
// and the one partially filled interval uses its exact slope and rounds up.
bool suffix_fits(const Deadlines &l, const Deadlines &u, int i, int floor,
                 int64_t spare) {
  int shift = 3 * i;
  if (floor <= shift)
    return false;
  int64_t total = 0;
  for (int j = i; j < n; ++j) {
    int a = max(l[j], floor), b = u[j];
    if (a > b)
      return true;
    int64_t capacity_lower = down[a] - up[b];
    if (a == b)
      total += up[b - shift];
    else if (spare >= capacity_lower) {
      total += up[a - shift];
      spare -= max<int64_t>(0, capacity_lower);
    } else {
      total +=
          up[b - shift] + ceiling(spare * a * b, (a - shift) * (b - shift));
      spare = 0;
    }
    if (total > Q)
      return false;
  }
  return true;
}

// Each mask in prepare_dual chooses one or both shortest jobs and real dates
// for their three visits. Subtracting h[d] from deadline d leaves a legal
// free-day deadline, since every d-day interval contains at most h[d] reserved
// days.
struct DualBox {
  int64_t budget, upper[MAX_DAY + 1][MAX_DAY + 1];
};
// With lambda = numerator/8, bound 8Q times the tightened density by
// numerator * Q * (1-1/a-1/p) plus the sum of the per-rank interval maxima
// of 8Q/(d-h[d]) - numerator*Q/d. A fixed but unreserved job is instead
// charged its tightened reciprocal directly. Upward endpoint rounding is
// conservative even when individual interval maxima are negative.
// All sums have absolute value less than 32*MAX_N*Q, which fits in int64_t.
static_assert(Q < INT64_MAX / (32 * MAX_N));
constexpr int dual_count = 21;
DualBox duals[dual_count];
int dual_used;

using Calendar = array<int, 6>;
using Windows = array<int, MAX_DAY + 1>;
Windows window_counts(const Calendar &dates, int count) {
  Windows h{};
  for (int d = 1; d <= MAX_DAY; ++d)
    for (int i = 0; i < count; ++i) {
      int j = i;
      while (j < count && dates[j] - dates[i] < d)
        ++j;
      h[d] = max(h[d], j - i);
    }
  return h;
}
void prepare_dual(int a, int p) {
  if (a < 7 || p < a || p >= 3 * a)
    throw std::logic_error("invalid dual domain");
  dual_used = 0;
  for (int mask : {3, 1, 2}) {
    Windows best{};
    int score = 1000000;
    bool found = false;
    for (int x = 1; x <= a; ++x)
      for (int y = 1; y <= p; ++y)
        for (int advance = 0; advance <= 1; ++advance) {
          Calendar dates{};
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
              if (gap < 1 || gap > deadline)
                legal = false;
              previous = dates[j];
            }
          }
          if (!legal)
            continue;
          std::sort(dates.begin(), dates.end());
          if (std::adjacent_find(dates.begin(), dates.begin() + used) !=
              dates.begin() + used)
            continue;
          Windows h = window_counts(dates, used);
          int s = 0;
          for (int d = p; d <= MAX_DAY; ++d)
            s += h[d];
          // Smaller h is preferable. Selection only affects speed; the selected
          // profile comes from an explicit collision-free calendar.
          if (s < score) {
            score = s;
            best = h;
            found = true;
          }
        }
    if (!found)
      continue;
    for (int numerator : {8, 9, 10, 11, 12, 14, 16}) {
      DualBox &table = duals[dual_used++];
      table.budget = 8 * Q - numerator * (Q - down[a] - down[p]);
      if (!(mask & 1))
        table.budget -= 8 * up[a - best[a]];
      if (!(mask & 2))
        table.budget -= 8 * up[p - best[p]];
      for (int lo = p; lo <= MAX_DAY; ++lo) {
        int64_t peak = INT64_MIN;
        for (int hi = lo; hi <= MAX_DAY; ++hi) {
          peak = max(peak, 8 * up[hi - best[hi]] - numerator * down[hi]);
          table.upper[lo][hi] = peak;
        }
      }
    }
  }
}
bool covered_dual(const Deadlines &l, const Deadlines &u) {
  for (int k = 0; k < dual_used; ++k) {
    auto &t = duals[k];
    int64_t cost = 0;
    for (int j = 2; j < n; ++j)
      cost += t.upper[l[j]][u[j]];
    if (cost <= t.budget)
      return true;
  }
  return false;
}

bool structurally_feasible(const Deadlines &l, const Deadlines &u) {
  // The reservation arguments apply for minima 7 and 8. The multiplicity
  // tests follow notes/six_exceptional_tasks.md and notes/deficiency_four.md
  // (the latter requires a common deadline >= 5). Keep the a=6 baseline.
  if (l[0] < 7)
    return false;
  if (covered_dual(l, u))
    return true;
  for (int j = 0; j < n; ++j)
    if (l[j] == u[j]) {
      int k = j + 1;
      while (k < n && u[k] == l[j])
        ++k;
      // Six exceptional tasks or at most four vacant columns.
      if (k - j >= n - 6 || k - j >= l[j] - 4)
        return true;
      j = k - 1;
    }
  // Reserve p,2p,3p for one fixed task. For any other deadline d the
  // loss in virtual density is 1/(d-h)-1/d, h=min(3,ceil(d/p)).
  // This decreases between the two jumps at p+1 and 2p+1.
  for (int i = 0; i < n && l[i] == u[i]; ++i) {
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
    if (extra <= down[p])
      return true;
  }
  return false;
}

void check_box(Deadlines l, Deadlines u) {
  if (box_limit && counts.boxes >= box_limit)
    throw BoxLimit{};
  if (counts.boxes == INT64_MAX)
    throw std::overflow_error("box counter overflow");
  ++counts.boxes;
  int64_t prefix[MAX_N + 1] = {};
  for (int j = 0; j < n; ++j) {
    if (l[j] > u[j]) {
      ++counts.empty;
      return;
    }
    prefix[j + 1] = prefix[j] + down[u[j]];
  }
  // In a globally least counterexample R_{i+1} > R_i(1+1/(3i)).
  // prefix_bound[i] is an upward integer bound on Q*R_i. Lower bounds
  // on prefix density use rounded-down reciprocals at the upper corner.
  if (l[0] == 8) {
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
      // Original prefix reciprocals were rounded down. Subtract one
      // unit per extra term to lower-bound the required increase.
      int64_t needed =
          (j + 1 - k) * (down[m] - 1) - (prefix[j + 1] - prefix[k]);
      int64_t allowed = spare;
      if (l[0] == 8)
        allowed = min(allowed, prefix_bound[j + 1] - prefix[j + 1]);
      if (needed > allowed)
        a = m + 1;
      else
        b = m;
    }
    l[j] = a;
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
  Word trial;
  for (int head = 0; head < n; ++head) {
    if (head && 3 * head - 2 > l[head - 1])
      break;
    for (int day = 0; day < 3 * n; ++day)
      trial[day] =
          day < 3 * head ? day / 3 : head + (day - 3 * head) % (n - head);
    if (certify(l, trial)) {
      ++counts.words;
      return;
    }
  }
  // Skip slow word proposals on visibly impossible lower-corner vectors.
  bool impossible = false;
  for (int i = 0; i < n && !impossible; ++i) {
    int t = l[i], demand = 0;
    for (int j = 0; j < n; ++j)
      demand += min(3, t / l[j]);
    impossible = demand > t;
  }
  if (!impossible && early_deadlines(l)) {
    ++counts.words;
    return;
  }
  int idx = 2;
  for (int j = 3; j < n; ++j)
    if (down[l[j]] - down[u[j]] > down[l[idx]] - down[u[idx]])
      idx = j;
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
    std::cerr << "Uncovered singleton:";
    for (int j = 0; j < n; ++j)
      std::cerr << " " << l[j];
    std::cerr << "\n";
    throw NoCertificate{};
  }
  int mid = 2 * l[idx] * u[idx] / (l[idx] + u[idx]);
  Deadlines left = u, right = l;
  for (int j = 0; j <= idx; ++j)
    left[j] = min(left[j], mid);
  for (int j = idx; j < n; ++j)
    right[j] = max(right[j], mid + 1);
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
  // for one-based indices j: see notes/minimum_five.md.
  for (int j = 2; j < n; ++j) {
    low[j] = second;
    high[j] = n + 2 * (j + 1) - 3;
  }
  int64_t spare = Q;
  for (int j = 0; j < n; ++j)
    spare -= down[high[j]];
  if (spare < 0)
    return;
  for (int j = 2; j < n; ++j) {
    int a = low[j], b = high[j] + 1;
    while (a < b) {
      int m = (a + b) / 2;
      bool covered = suffix_fits(low, high, j, m, spare);
      if (!covered && minimum >= 7) {
        Deadlines raised = low;
        for (int t = j; t < n; ++t)
          raised[t] = max(raised[t], m);
        covered = covered_dual(raised, high);
      }
      if (covered)
        b = m;
      else
        a = m + 1;
    }
    int cap = a - 1;
    if (cap < low[j])
      return;
    for (int k = j; k >= 0 && high[k] > cap; --k) {
      spare += down[high[k]] - down[cap];
      high[k] = cap;
    }
    if (spare < 0)
      return;
  }
  check_box(low, high);
}

int main(int argc, char **argv) {
  if (argc != 2 && argc != 4 && argc != 6 && argc != 7) {
    std::cerr << "Usage: check-least MINIMUM [FIRST_SECOND LAST_SECOND [FIRST_N LAST_N [BOX_LIMIT]]]\n";
    return 2;
  }
  int minimum = std::stoi(argv[1]);
  if (minimum < 6 || minimum > 8)
    return 2;
  int first = argc >= 4 ? std::stoi(argv[2]) : minimum,
      last = argc >= 4 ? std::stoi(argv[3]) : 3 * minimum - 1;
  if (first < minimum || first > last || last >= 3 * minimum)
    return 2;
  const int bound = minimum == 6 ? 41 : minimum == 7 ? 47 : 54;
  const int first_n = argc >= 6 ? std::stoi(argv[4]) : minimum + 2;
  const int last_n = argc >= 6 ? std::stoi(argv[5]) : bound;
  box_limit = argc == 7 ? std::stoll(argv[6]) : 0;
  if (first_n < minimum + 2 || last_n > bound || first_n > last_n || box_limit < 0)
    return 2;
  bool all_verified = true;
  if (const char *v = std::getenv("CHECK_LEAST_CACHE")) {
    cache_capacity = std::stoi(v);
    if (cache_capacity < 0 || cache_capacity > 100000) return 2;
  }
  if (const char *path = std::getenv("CHECK_LEAST_DUMP_WORDS")) {
    dump_words.open(path, std::ios::app);
    if (!dump_words) throw std::runtime_error("cannot open word dump");
  }
  load_words();
  for (int d = 1; d <= MAX_DAY; ++d) {
    down[d] = Q / d;
    up[d] = ceiling(Q, d);
  }
  for (int second = first; second <= last; ++second) {
    if (minimum >= 7)
      prepare_dual(minimum, second);
    // n < (7+3 sqrt(5))/2 * minimum. The second-deadline theorem
    // handles n<=second+1. If second>=3*minimum, the prefix [minimum]
    // followed by a suffix tightened by 3 works from original density.
    bool branch_verified = true;
    int finished = 0;
    for (n = max(second + 2, first_n); n <= last_n; ++n) {
      counts = {};
      cache_counts = {};
      frontier.clear();
      auto start = std::chrono::steady_clock::now();
      if (cache_capacity)
        for (const auto &w : extra_words[n]) remember(w);
      const char *status = "verified";
      try {
        check_size(minimum, second);
        ++finished;
      } catch (const BoxLimit &) {
        status = "box_limit";
        branch_verified = false;
      } catch (const NoCertificate &) {
        status = "no_certificate";
        branch_verified = false;
      }
      std::cout << "a=" << minimum << " second=" << second << " n=" << n
                << " boxes=" << counts.boxes << " words=" << counts.words
                << " splits=" << counts.cuts << " empty=" << counts.empty
                << " structural=" << counts.structural
                << " cache_hits=" << cache_counts.hits
                << " cache_probes=" << cache_counts.probes
                << " cache_inserts=" << cache_counts.inserts
                << " cache_dominated=" << cache_counts.dominated
                << " cache_evictions=" << cache_counts.evictions
                << " cache_peak=" << cache_counts.peak
                << " edf=" << cache_counts.edf
                << " clock=" << cache_counts.clock
                << " dfs=" << cache_counts.dfs
                << " ms=" << std::chrono::duration_cast<std::chrono::milliseconds>(
                     std::chrono::steady_clock::now()-start).count()
                << " " << status << "\n"
                << std::flush;
    }
    const bool full_branch = branch_verified && first_n <= second + 2 && last_n == bound;
    std::cout << "a=" << minimum << " second=" << second
              << " sizes_verified=" << finished << " "
              << (full_branch ? "branch_verified" : branch_verified ? "range_verified" : "incomplete")
              << "\n" << std::flush;
    all_verified &= branch_verified;
  }
  return all_verified ? 0 : 1;
}
