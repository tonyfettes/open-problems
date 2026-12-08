// Rule out minima 6 and (for the requested subranges) 7 in a global
// minimum-task counterexample to density-one 3-Visits. Run from 3-Visits:
//   c++ -O3 -std=c++17 scripts/check_least_minimum.cpp -o /tmp/check-least
//   /tmp/check-least 6
// Optional second-deadline range: /tmp/check-least 7 7 10
//
// Global minimality supplies a schedule for every smaller density-one
// instance, including a suffix whose deadlines have been tightened below the
// original minimum. See notes/three_date_span.md and notes/minimum_five.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using std::array;
using std::int64_t;
using std::max;
using std::min;

constexpr int MAX_N = 47;
constexpr int MAX_DAY = 3 * MAX_N;
using Deadlines = array<int, MAX_N>;
using Word = array<int, MAX_DAY>;

int n;
struct Counts {
  int64_t boxes = 0, words = 0, cuts = 0, empty = 0, structural = 0;
};
Counts counts;

// All estimates are integers in units of 1/Q. Over the supported range the
// largest numerator in a chord evaluation is Q * MAX_DAY^2 + MAX_DAY^2.
// Prefix sums and needed masses are at most MAX_N * Q in magnitude.
constexpr int64_t Q = int64_t{1} << 44;
static_assert(Q < INT64_MAX / (MAX_DAY * MAX_DAY + 1));
int64_t down[MAX_DAY + 1], up[MAX_DAY + 1];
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

bool early_deadlines(const Deadlines &d) {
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
        if (day == 3 * n && valid(d, word))
          return true;
      }
    }
  }
  return false;
}

bool clock_words(const Deadlines &d, int attempts) {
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
    if (valid(d, word))
      return true;
  }
  return false;
}

bool search_word(const Deadlines &d, int limit, int mode) {
  Word word{};
  Deadlines last{}, count{};
  auto go = [&](auto &&self, int day) -> bool {
    if (day == 3 * n + 1)
      return valid(d, word);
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
  // Only run this optional rule for minimum seven. For minimum six the
  // finite check depends only on minimality, density and physical words.
  if (l[0] != 7)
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
  ++counts.boxes;
  int64_t prefix[MAX_N + 1] = {};
  for (int j = 0; j < n; ++j) {
    if (l[j] > u[j]) {
      ++counts.empty;
      return;
    }
    prefix[j + 1] = prefix[j] + down[u[j]];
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
      if (needed > spare)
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
  // First try a contiguous triple for each prefix task, then three rounds.
  Word trial;
  for (int head = 0; head < n; ++head) {
    if (head && 3 * head - 2 > l[head - 1])
      break;
    for (int day = 0; day < 3 * n; ++day)
      trial[day] =
          day < 3 * head ? day / 3 : head + (day - 3 * head) % (n - head);
    if (valid(l, trial)) {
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
    throw std::runtime_error("no certificate");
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
      if (!covered && minimum == 7) {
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
  if (argc != 2 && argc != 4) {
    std::cerr << "Usage: check-least MINIMUM [FIRST_SECOND LAST_SECOND]\n";
    return 2;
  }
  int minimum = std::stoi(argv[1]);
  if (minimum != 6 && minimum != 7)
    return 2;
  int first = argc == 4 ? std::stoi(argv[2]) : minimum,
      last = argc == 4 ? std::stoi(argv[3]) : 3 * minimum - 1;
  if (first < minimum || first > last || last >= 3 * minimum)
    return 2;
  for (int d = 1; d <= MAX_DAY; ++d) {
    down[d] = Q / d;
    up[d] = ceiling(Q, d);
  }
  for (int second = first; second <= last; ++second) {
    counts = {};
    if (minimum == 7)
      prepare_dual(minimum, second);
    // n < (7+3 sqrt(5))/2 * minimum. The second-deadline theorem
    // handles n<=second+1. If second>=3*minimum, the prefix [minimum]
    // followed by a suffix tightened by 3 works from original density.
    int bound = minimum == 6 ? 41 : 47;
    for (n = second + 2; n <= bound; ++n)
      check_size(minimum, second);
    std::cout << "a=" << minimum << " second=" << second
              << " boxes=" << counts.boxes << " words=" << counts.words
              << " splits=" << counts.cuts << " empty=" << counts.empty
              << " structural=" << counts.structural << " verified\n"
              << std::flush;
  }
}
