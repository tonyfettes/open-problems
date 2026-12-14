// Generate a proposed proof tree for the prefix scaling theorem.
// Pipe standard output to verify_prefix_scale.py with the same arguments.
// No conclusions depend on the correctness or completeness of the search.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

namespace {
constexpr int K = 40;
constexpr int64_t Q = 1000000000000000LL;
using Money = int64_t;
using Vector = array<int, K>;
using Word = array<int, 3 * K>;
using Triple = array<int, 3>;

Triple replace_one(Triple p, int a, int b) {
  for (int &t : p)
    if (t == a) {
      t = b;
      break;
    }
  if (p[0] > p[1])
    swap(p[0], p[1]);
  if (p[1] > p[2])
    swap(p[1], p[2]);
  if (p[0] > p[1])
    swap(p[0], p[1]);
  return p;
}

struct Search {
  int n, T, D;
  bool scaled;
  Money cap;
  array<Money, 3 * K + 1> weight{}, last{};
  int64_t nodes = 0, words = 0;
  uint32_t seed = 382;
  uint32_t draw() {
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
  }
  struct Entry {
    Vector need;
    Word word;
    int64_t id;
  };
  vector<Entry> cache;
  int near = -1;
  Search(int count, bool scaled, int num, int den)
      : n(count), T(3 * n), D(T - 3), scaled(scaled) {
    cap = (__int128(num) * Q + den - 1) / den;
    for (int i = 1; i <= D; i++) {
      weight[i] = Q / (i + int(scaled));
      last[i] = (scaled ? Q - cap : Q) / (i + int(scaled));
    }
  }

  bool remember(const Vector &d, const Word &seq) {
    Vector count{}, required{}, prev{};
    for (int day = 1; day <= T; day++) {
      int j = seq[day - 1];
      if (j < 0 || j >= n || ++count[j] > 3)
        throw logic_error("invalid word");
      required[j] = max(required[j], day - prev[j]);
      prev[j] = day;
    }
    for (int i = 0; i < n; i++)
      if (required[i] > d[i])
        return false;
    // Relabel so an earlier word can seed the search at a nearby box.
    Vector order{}, rank{};
    iota(order.begin(), order.begin() + n, 0);
    sort(order.begin(), order.begin() + n, [&](int i, int j) {
      return pair(required[i], i) < pair(required[j], j);
    });
    for (int i = 0; i < n; i++)
      rank[order[i]] = i;
    sort(required.begin(), required.begin() + n);
    Word canon{};
    cout << "w ";
    for (int i = 0; i < T; i++) {
      canon[i] = rank[seq[i]];
      cout << char('A' + canon[i]);
    }
    cout << '\n';
    if (cache.size() == 1024)
      cache.erase(cache.begin(), cache.begin() + 128);
    cache.push_back({required, canon, words++});
    return true;
  }
  bool lookup(const Vector &d) {
    near = -1;
    int best = 4;
    for (int i = int(cache.size()) - 1; i >= 0; --i) {
      int ex = 0;
      for (int j = 0; j < n && ex < best; j++)
        ex += max(0, cache[i].need[j] - d[j]);
      if (ex == 0) {
        cout << "r " << cache[i].id << '\n';
        return true;
      }
      if (ex < best) {
        best = ex;
        near = i;
      }
    }
    return false;
  }

  // Reserve pairs with gap d_i and give the remaining dates to the
  // tasks in order of their last due dates. Only used as a proposal.
  bool pairs(const Vector &d, int budget = 0) {
    array<int, 6 * K + 1> jobs{};
    Vector p{}, order{};
    auto visit = [&](auto &&self, int j) -> bool {
      if (j < n) {
        int x = d[j];
        int top = j && d[j - 1] == x ? p[j - 1] - 1 : x;
        for (int t = top; t > 0; --t) {
          if (jobs[t] || jobs[t + x])
            continue;
          p[j] = t;
          jobs[t] = jobs[t + x] = j + 1;
          if (self(self, j + 1))
            return true;
          if (--budget < 0)
            break;
          jobs[t] = jobs[t + x] = 0;
        }
        return false;
      }
      auto filled = jobs;
      iota(order.begin(), order.begin() + n, 0);
      sort(order.begin(), order.begin() + n,
           [&](int i, int j) { return p[i] + 2 * d[i] < p[j] + 2 * d[j]; });
      int t = 1;
      for (int k = 0; k < n; k++) {
        int i = order[k];
        while (filled[t])
          ++t;
        if (t > p[i] + 2 * d[i])
          return false;
        filled[t] = i + 1;
      }
      Word seq{};
      int used = 0;
      for (int v : filled)
        if (v)
          seq[used++] = v - 1;
      return remember(d, seq);
    };
    return visit(visit, 0);
  }

  // Use one long deadline to move all shorter tasks. See cumulative_rows.md.
  bool one_long(const Vector &d) {
    if (d[0] >= n || d[n - 1] <= n)
      return false;
    Vector col{};
    int r = 0;
    while (r < n && d[r] < n) {
      col[r + 1] = col[r] + n - d[r];
      if (col[r + 1] + 1 > min(d[0], d[n - 1] - n))
        return false;
      ++r;
    }
    Word w{};
    int j = 0, fixed = r;
    for (int x = 0; x < n; x++) {
      if (j <= r && col[j] == x) {
        w[x] = max(0, j - 1);
        w[n + x] = j < r ? j : n - 1;
        w[2 * n + x] = j + 1 < r ? j + 1 : n - 1;
        ++j;
      } else {
        w[x] = w[n + x] = w[2 * n + x] = fixed++;
      }
    }
    return remember(d, w);
  }

  // Variant with width n-1, postponing one more label to row three.
  // The last column of the chain hosts the earlier of the two donors.
  bool two_late(const Vector &d) {
    int m = n - 1, x = n - 2, y = n - 1;
    if (d[0] >= m || d[x] <= m || d[y] <= 2 * m)
      return false;
    Vector col{};
    int r = 0;
    while (r < x && d[r] < m) {
      col[r + 1] = col[r] + m - d[r];
      if (col[r + 1] >= m)
        return false;
      ++r;
    }
    Word w{};
    int j = 0, fixed = r;
    for (int t = 0; t < m; ++t) {
      if (j <= r && col[j] == t) {
        w[t] = max(0, j - 1);
        w[m + t] = j < r ? j : x;
        w[2 * m + t] = j + 1 < r ? j + 1 : (j == r ? x : y);
        ++j;
      } else {
        w[t] = w[m + t] = w[2 * m + t] = fixed++;
      }
    }
    w[3 * m] = x;
    w[3 * m + 1] = w[3 * m + 2] = y;
    return remember(d, w);
  }

  // Try rows of width n+k. Each of k-2t extra opening slots belongs
  // to one task that will get two visits in the first row. Another
  // 3t slots finish t tasks. Use a vacant column q in row two for
  // each larger task and choose its preceding column p >= q+D-d.
  bool chains(const Vector &d) {
    if (d[0] >= n) {
      Word seq{};
      for (int i = 0; i < T; i++)
        seq[i] = i % n;
      return remember(d, seq);
    }
    for (int k = 1; k <= min(n, d[n - 1] - n); k++) {
      int width = n + k;
      for (int t = 0; t <= k / 2; t++) {
        int s = k - 2 * t;
        if (t && 3 * t - 2 > d[t - 1])
          continue;
        for (int mode = 0; mode < 3; mode++) {
          array<int, 6 * K + 1> jobs{};
          array<bool, 2 * K + 1> active{};
          Vector back{}, ord{};
          for (int j = 1; j <= 3 * t; j++) {
            jobs[j] = 1 + (j - 1) / 3;
            active[j] = true;
          }
          bool ok = true;
          for (int j = 3 * t + 1; j <= 3 * t + s; j++) {
            int i = j - 1 - 2 * t;
            if (j > d[i]) {
              ok = false;
              break;
            }
            jobs[j] = i + 1;
            active[j] = true;
          }
          for (int i = t; i < n && ok; i++) {
            int q = 1;
            if (i < t + s)
              q = 3 * t + (i - t) + 1;
            else
              while (q <= width && !active[q])
                q++;
            if (q > width) {
              ok = false;
              break;
            }
            int h = max(0, width - d[i]);
            if (h == 0 && i >= t + s) {
              q = 1;
              while (jobs[q])
                q++;
              jobs[q] = jobs[width + q] = i + 1;
              back[i] = width + q + d[i];
              ord[i] = i;
              continue;
            }
            int p = q + h;
            if (i < t + s && mode == 1)
              p = 1;
            if (i < t + s && mode == 2)
              p = min(width, d[i] + q);
            while (1 <= p && p <= width && jobs[p])
              p += i < t + s && mode == 2 ? -1 : 1;
            if (p < 1 || p > width) {
              ok = false;
              break;
            }
            if (i < t + s) {
              if (p > q + d[i]) {
                ok = false;
                break;
              }
              if (mode == 0) {
                active[q] = false;
                jobs[width + q] = i + 1;
                back[i] = 0;
              } else
                back[i] = max(q, p) + d[i];
            } else {
              if (p > d[i]) {
                ok = false;
                break;
              }
              active[q] = false;
              jobs[width + q] = i + 1;
              back[i] = width + q + d[i];
            }
            jobs[p] = i + 1;
            active[p] = true;
            ord[i] = i;
          }
          if (!ok)
            continue;
          sort(ord.begin() + t, ord.begin() + n,
               [&](int i, int j) { return back[i] < back[j]; });
          int free = width + 1;
          for (int j = t; j < n; j++) {
            int i = ord[j];
            if (!back[i])
              continue;
            while (jobs[free])
              ++free;
            if (free > back[i]) {
              ok = false;
              break;
            }
            jobs[free] = i + 1;
          }
          if (ok) {
            Word seq{};
            int len = 0;
            for (int x : jobs)
              if (x)
                seq[len++] = x - 1;
            if (remember(d, seq))
              return true;
          }
          if (!s)
            break;
        }
      }
    }
    return false;
  }

  // Randomized day swaps, using the same general idea as the small
  // minimum checker. Penalty is total excess of the three waits.
  bool swap_search(const Vector &d, int restarts, int steps) {
    auto penalty = [&](int i, Triple p) {
      return max(0, p[0] - d[i]) + max(0, p[1] - p[0] - d[i]) +
             max(0, p[2] - p[1] - d[i]);
    };
    for (int r = 0; r < restarts; r++) {
      Word seq{};
      if (r == 0 && near != -1)
        seq = cache[near].word;
      else {
        array<pair<int, int>, 3 * K> events{};
        for (int i = 0; i < n;) {
          int k = i + 1;
          while (k < n && d[k] == d[i])
            ++k;
          int shift = r ? int(draw() % 65536) : 32768;
          for (int j = i; j < k; j++)
            for (int t = 0; t < 3; t++) {
              int value = ((j - i) * 65536 + shift) / (k - i) + 65536 * t;
              events[3 * j + t] = {d[j] * value, j};
            }
          i = k;
        }
        sort(events.begin(), events.begin() + T);
        for (int j = 0; j < T; j++)
          seq[j] = events[j].second;
      }
      array<Triple, K> pos{};
      Vector counts{}, cost{};
      for (int t = 1; t <= T; t++) {
        int j = seq[t - 1];
        pos[j][counts[j]++] = t;
      }
      int total = 0;
      for (int j = 0; j < n; j++) {
        cost[j] = penalty(j, pos[j]);
        total += cost[j];
      }
      for (int step = 0; step < steps && total; step++) {
        if (step >= 400 && total > 8)
          break;
        int i = draw() % n;
        while (!cost[i])
          i = (i + 1) % n;
        Triple p = pos[i];
        int k = p[0] > d[i] ? 0 : (p[1] - p[0] > d[i] ? 1 : 2);
        if (k && (draw() & 1))
          --k;
        int lo = k ? 1 + p[k - 1] : 1, hi = k < 2 ? p[k + 1] - 1 : T;
        if (k < 2)
          lo = max(lo, p[k + 1] - d[i]);
        hi = min(hi, (k ? p[k - 1] : 0) + d[i]);
        if (hi < lo) {
          lo = 1;
          hi = T;
        }
        int first = p[k], pick = 0, least = 1000000;
        for (int trial = 0; trial < 20; trial++) {
          int t = trial < 12 ? lo + int(draw() % (hi - lo + 1))
                             : 1 + int(draw() % T);
          int j = seq[t - 1];
          if (j == i)
            continue;
          int delta = penalty(i, replace_one(p, first, t)) +
                      penalty(j, replace_one(pos[j], t, first)) - cost[i] -
                      cost[j];
          if (delta < least) {
            least = delta;
            pick = t;
            if (total + least == 0)
              break;
          }
        }
        if (!pick || (least > 0 && draw() % 10))
          continue;
        int j = seq[pick - 1];
        pos[i] = replace_one(pos[i], first, pick);
        pos[j] = replace_one(pos[j], pick, first);
        cost[i] = penalty(i, pos[i]);
        cost[j] = penalty(j, pos[j]);
        total += least;
        swap(seq[first - 1], seq[pick - 1]);
      }
      if (total == 0 && remember(d, seq))
        return true;
    }
    return false;
  }

  void visit(Vector l, Vector u) {
    ++nodes;
    Money prefix[K + 1] = {};
    for (int j = 0; j < n; j++)
      prefix[j + 1] = prefix[j] + (j == n - 1 ? last : weight)[u[j]];
    Money room = cap - prefix[n];
    if (room < 0) {
      cout << "-\n";
      return;
    }
    if (cap > Q && u[0] == n - 1 && u[n - 1] == n + 1 &&
        all_of(u.begin() + 1, u.begin() + n - 1,
               [&](int d) { return d == n; })) {
      cout << "e\n";
      return;
    }
    // Tighten each lower endpoint by the least possible cost if this
    // rank is capped. The verifier uses the original box throughout.
    int split = -1;
    Money score = -1;
    for (int j = 0; j < n; j++) {
      int a = max(l[j], j ? l[j - 1] : 1), b = u[j];
      while (a < b) {
        int m = (a + b) / 2;
        int k = upper_bound(u.begin(), u.begin() + j + 1, m) - u.begin();
        Money added = (j + 1 - k) * weight[m] +
                      (j == n - 1 ? last[m] - weight[m] : 0) -
                      (prefix[j + 1] - prefix[k]);
        if (added > room)
          a = m + 1;
        else
          b = m;
      }
      if (a > u[j]) {
        cout << "-\n";
        return;
      }
      l[j] = a;
      if (l[j] < u[j] && weight[a] - weight[u[j]] > score) {
        split = j;
        score = weight[a] - weight[u[j]];
      }
    }

    array<int, 3 * K + 1> due{};
    Money rho = 0;
    for (int i = 0; i < n; i++) {
      rho += Q / l[i];
      for (int t = 1; t <= 3 && t * l[i] <= T; t++)
        due[t * l[i]]++;
    }
    bool possible = true;
    for (int t = 1, sum = 0; t <= T; t++)
      if ((sum += due[t]) > t) {
        possible = false;
        break;
      }
    if (possible) {
      if (lookup(l) || pairs(l))
        return;
      if (cap > Q && one_long(l))
        return;
      if ((rho <= Q * 105 / 100 || split < 0) && chains(l))
        return;
      if ((rho <= Q * 106 / 100 || near != -1) && swap_search(l, 1, 250))
        return;
      if (cap > Q && split < 0 && pairs(l, 200000))
        return;
      if (split < 0 && swap_search(l, 80, 12000))
        return;
      if (cap > Q && split < 0 && two_late(l))
        return;
    }
    if (split < 0) {
      // Fixed-point rounding can retain an equality at a strict bound.
      // The independent reader will reject an empty leaf unless justified.
      if (scaled && room < 2 * n) {
        cout << "-\n";
        return;
      }
      cerr << "uncovered n=" << n;
      for (int i = 0; i < n; i++)
        cerr << " " << l[i];
      cerr << '\n';
      throw runtime_error("no proposal");
    }
    int m = (l[split] + u[split]) / 2;
    cout << "s " << split << " " << m << '\n';
    Vector left = u;
    for (int i = 0; i <= split; i++)
      left[i] = min(left[i], m);
    visit(l, left);
    for (int i = split; i < n; i++)
      l[i] = max(l[i], m + 1);
    visit(l, u);
  }

  void run() {
    Vector l{}, u{};
    l.fill(1);
    u.fill(D);
    visit(l, u);
    cerr << "n=" << n << " nodes=" << nodes << " words=" << words << '\n';
  }
};
} // namespace

int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  if (argc != 4) {
    cerr << "usage: generate N NUM DEN | generate --fixed FIRST LAST\n";
    return 2;
  }
  if (string(argv[1]) == "--fixed") {
    int first = stoi(argv[2]), last = stoi(argv[3]);
    if (first < 2 || first > last || last > K)
      return 2;
    try {
      for (int n = first; n <= last; n++) {
        int den = n * n * n - n;
        Search(n, false, den + 2, den).run();
      }
    } catch (const exception &e) {
      cerr << e.what() << '\n';
      return 1;
    }
    return 0;
  }
  int N = stoi(argv[1]), a = stoi(argv[2]), b = stoi(argv[3]);
  if (N < 2 || N > K || a <= 0 || a >= b)
    return 2;
  try {
    for (int n = 2; n <= N; n++)
      Search(n, n == N, a, b).run();
  } catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
  }
  return 0;
}
