// Produce a candidate coverage tree. A separate Python verifier checks every
// split, every arithmetic bound, and every visit of every scheduled leaf.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <tuple>

namespace {
constexpr int N = 36;
constexpr int64_t unit = 1'000'000'000'000'000LL;
using List = std::array<int, N>;

struct Search {
  int n, offset, top;
  int64_t weights[4 * N + 1]{};
  int64_t nodes = 0, tries = 0, steps = 0, calls = 0;
  List d{}, due{}, done{};
  char word[3 * N + 2]{};

  // This procedure can give up. Only a complete word can certify a leaf.
  bool dfs(int t) {
    if (t > 3 * n)
      return true;
    if (!calls)
      return false;
    --calls;
    ++steps;
    int freq[3 * N + 1] = {};
    int order[N], count = 0;
    for (int i = 0; i < n; ++i)
      if (done[i] < 3) {
        if (due[i] < t)
          return false;
        for (int j = done[i], h = due[i]; j < 3 && h <= 3 * n; ++j, h += d[i])
          ++freq[h];
        int k = count;
        while (k && d[order[k - 1]] == d[i] && done[order[k - 1]] != done[i])
          --k;
        if (k && d[order[k - 1]] == d[i]) {
          if (due[order[k - 1]] > due[i])
            order[k - 1] = i;
        } else
          order[count++] = i;
      }
    for (int j = t, sum = t - 1; j <= 3 * n; ++j)
      if ((sum += freq[j]) > j)
        return false;
    std::sort(order, order + count, [&](int i, int j) {
      return std::tuple(due[i], d[i], -done[i]) <
             std::tuple(due[j], d[j], -done[j]);
    });
    for (int k = 0; k < count && calls; ++k) {
      int i = order[k], old = due[i];
      due[i] = t + d[i];
      ++done[i];
      word[t - 1] = 'A' + i;
      if (dfs(t + 1))
        return true;
      --done[i];
      due[i] = old;
      if (old == t)
        return false;
    }
    return false;
  }

  // Try two dates a full period apart. Count their occupied days and
  // complete on the remaining days by increasing terminal due date.
  bool reserve(int i, int *used, int &budget) {
    if (i == n) {
      int order[N];
      for (int j = 0; j < n; ++j)
        order[j] = j;
      std::sort(order, order + n, [&](int a, int b) {
        return due[a] + 2 * d[a] < due[b] + 2 * d[b];
      });
      int j = 0, k = 0;
      for (int t = 1; k < 3 * n; ++t) {
        if (used[t])
          word[k++] = char('A' + used[t] - 1);
        else if (j < n) {
          int label = order[j++];
          if (t > due[label] + 2 * d[label])
            return false;
          word[k++] = char('A' + label);
        }
      }
      return true;
    }
    int start = (i && d[i] == d[i - 1]) ? due[i - 1] - 1 : d[i] - offset;
    for (int t = start; t > 0 && budget; --t) {
      if (used[t] || used[t + d[i]])
        continue;
      --budget;
      due[i] = t;
      used[t] = used[t + d[i]] = i + 1;
      if (reserve(i + 1, used, budget))
        return true;
      used[t] = used[t + d[i]] = 0;
    }
    return false;
  }

  uint32_t state = 382;
  int pick(int size) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state % size;
  }

  // Only try random pairwise swaps when a single input is still pending.
  bool improve(int attempts) {
    using Times = std::array<int, 3>;
    auto score = [&](int i, Times p) {
      std::sort(p.begin(), p.end());
      return std::max(0, p[0] + offset - d[i]) +
             std::max(0, p[1] - p[0] - d[i]) + std::max(0, p[2] - p[1] - d[i]);
    };
    for (int k = 0; k < attempts; ++k) {
      Times times[N];
      List cost{};
      int total = 0;
      for (int i = 0; i < n; ++i) {
        int t = i + 1;
        times[i] = {t, t + n, t + 2 * n};
        cost[i] = score(i, times[i]);
        total += cost[i];
      }
      for (int round = 0; round < 1200 && total; ++round) {
        int i = pick(n);
        while (!cost[i])
          i = (i + 1) % n;
        int best = 100000, l = -1, s = -1, q = -1;
        for (int trial = 0; trial < 20; ++trial) {
          int j = pick(n);
          if (j == i)
            continue;
          int a = pick(3), b = pick(3);
          std::swap(times[i][a], times[j][b]);
          int delta =
              score(i, times[i]) + score(j, times[j]) - cost[i] - cost[j];
          std::swap(times[i][a], times[j][b]);
          if (delta < best) {
            best = delta;
            l = j;
            s = a;
            q = b;
          }
        }
        if (l < 0 || (best > 0 && pick(20)))
          continue;
        std::swap(times[i][s], times[l][q]);
        total += best;
        cost[i] = score(i, times[i]);
        cost[l] = score(l, times[l]);
      }
      if (total == 0) {
        for (int i = 0; i < n; ++i)
          for (int t : times[i])
            word[t - 1] = 'A' + i;
        return true;
      }
    }
    return false;
  }

  bool schedule(const List &l, bool singleton) {
    d = l;
    ++tries;
    int used[8 * N + 1] = {}, budget = singleton ? 3000 : n;
    if (reserve(0, used, budget)) {
      std::cout << "w " << word << '\n';
      return true;
    }
    for (int i = 0; i < n; ++i) {
      due[i] = d[i] - offset;
      done[i] = 0;
    }
    calls = singleton ? 4000 : 6 * n;
    if (!dfs(1) && !(singleton && improve(600)))
      return false;
    std::cout << "w " << word << '\n';
    return true;
  }

  void visit(List l, List u) {
    ++nodes;
    int64_t cost[N + 1] = {};
    for (int i = 0; i < n; ++i)
      cost[i + 1] = cost[i] + (i ? 2 : offset + 2) * weights[u[i]];
    auto left = 2 * unit - cost[n];
    if (left < 0) {
      std::cout << "-\n";
      return;
    }
    int split = -1;
    int64_t best = -1;
    for (int j = 0; j < n; ++j) {
      int a = std::max(l[j], j ? l[j - 1] : 1), b = u[j];
      while (a < b) {
        int m = (a + b) / 2;
        int k = std::upper_bound(u.begin(), u.begin() + j + 1, m) - u.begin();
        int64_t extra = (2 * (j + 1 - k) + (k ? 0 : offset)) * weights[m] -
                        (cost[j + 1] - cost[k]);
        if (extra > left)
          a = m + 1;
        else
          b = m;
      }
      l[j] = a;
      int64_t score = (j ? 2 : offset + 2) * (weights[a] - weights[u[j]]);
      if (a < u[j] && score > best) {
        split = j;
        best = score;
      }
    }
    if (schedule(l, split < 0))
      return;
    if (split < 0) {
      std::cerr << "Unresolved at offset " << offset;
      for (int j = 0; j < n; ++j)
        std::cerr << " " << l[j];
      std::cerr << "\n";
      std::exit(1);
    }
    int mid = (l[split] + u[split]) / 2;
    std::cout << "s " << split << " " << mid << '\n';
    List v = u;
    for (int j = 0; j <= split; ++j)
      v[j] = std::min(v[j], mid);
    visit(l, v);
    for (int j = split; j < n; ++j)
      l[j] = std::max(l[j], mid + 1);
    visit(l, u);
  }

  void run(int count, int c) {
    n = count;
    offset = c;
    top = c + 3 * n - 3;
    for (int j = 1; j <= top; ++j)
      weights[j] = unit / j;
    List l{}, u{};
    for (int i = 0; i < n; ++i) {
      l[i] = c + i + 1;
      u[i] = top;
    }
    u[0] = n - 1;
    visit(l, u);
  }
};
} // namespace

int main(int argc, char **argv) {
  if (argc != 2 || std::atoi(argv[1]) < 3 || std::atoi(argv[1]) > N) {
    std::cerr << "Usage: generate_offset LIMIT (3 through " << N << ")\n";
    return 2;
  }
  std::ios::sync_with_stdio(false);
  for (int n = 3; n <= std::atoi(argv[1]); ++n) {
    Search s;
    for (int c = 1; c <= n - 2; ++c)
      s.run(n, c);
    std::cerr << "n=" << n << " nodes=" << s.nodes << " proposals=" << s.tries
              << " steps=" << s.steps << "\n";
  }
}
