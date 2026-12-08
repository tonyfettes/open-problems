// Check coverage of the folded real-period region by certified monotone boxes.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;

constexpr int tasks = 9;
constexpr int maximum = 18 * 32;
using Point = array<int, tasks>;
using Bits = uint64_t;
using Candidates = vector<pair<size_t, Bits>>;

class Coverage {
    static constexpr int64_t scale = 100000000;
    const bool bounded;
    const int grid;
    const int numerator, denominator;
    const int64_t budget;
    array<int64_t, maximum + 1> reciprocal{}, half_reciprocal{};
    array<array<vector<Bits>, maximum + 1>, tasks> fits;
    array<bool, maximum + 1> admissible{};
    size_t chunks;
    uint64_t checked = 0;

    // Both sums round down. Exceeding the budget rules out even the upper
    // corner of the cell. An optional cap tests the ordered prefix ending at i.
    bool possible(const Point& upper, int i = -1, int cap = 0) const {
        int64_t potential = 0, predecessor = 0;
        for (int j = 0; j < tasks; ++j) {
            int index = j <= i ? min(upper[j], cap) : upper[j];
            if (j < tasks - 1) potential += reciprocal[index];
            predecessor += j == 0 ? half_reciprocal[index] : reciprocal[index];
        }
        return potential <= budget && predecessor <= budget;
    }

    bool two_groups(const Point& lower) const {
        for (int k = 1; k < tasks; ++k) {
            if (k * grid * lower[k] + (tasks - k) * grid * lower[0] <= lower[k] * lower[0])
                return true;
        }
        return false;
    }

    bool contains(const Point& lower, const Candidates& candidates) const {
        constexpr Point order{0, 8, 4, 2, 6, 1, 3, 5, 7};
        for (auto [chunk, bits] : candidates) {
            for (int j : order) {
                bits &= fits[j][lower[j]][chunk];
                if (!bits) break;
            }
            if (bits) return true;
        }
        return false;
    }

    void visit(Point lower, Point upper, const Candidates& candidates) {
        ++checked;
        if (!possible(upper)) return;
        for (int i = 0; i < tasks; ++i) {
            int low = i == 0 ? lower[i] : max(lower[i], lower[i - 1]);
            int high = upper[i];
            if (low < high && possible(upper, i, low)) high = low;
            while (low < high) {
                int mid = (low + high) / 2;
                if (possible(upper, i, mid)) high = mid;
                else low = mid + 1;
            }
            lower[i] = low;
        }
        // The largest remaining period is at most twice the smallest.
        lower.front() = max(lower.front(), (lower.back() + int(bounded)) / 2);
        upper.back() = min(upper.back(), 2 * upper.front() + int(!bounded));
        for (int i = 1; i < tasks; ++i) lower[i] = max(lower[i], lower[i - 1]);
        for (int i = tasks - 2; i >= 0; --i) upper[i] = min(upper[i], upper[i + 1]);
        if (bounded) {
            // A folded period is an original integer deadline divided by a power of two.
            // With minimum folded period above five and maximum deadline 132, depth is at most four.
            for (int i = 0; i < tasks; ++i) {
                while (lower[i] <= upper[i] && !admissible[lower[i]]) ++lower[i];
                while (lower[i] <= upper[i] && !admissible[upper[i]]) --upper[i];
            }
        }
        for (int i = 0; i < tasks; ++i) if (lower[i] > upper[i]) return;
        if (two_groups(lower) || contains(lower, candidates)) return;
        if (lower == upper) {
            cerr << "Uncovered grid cell";
            for (int x : lower) cerr << ' ' << x;
            cerr << '\n';
            throw runtime_error("incomplete coverage");
        }

        int cut = 0;
        for (int i = 1; i < tasks; ++i) {
            if ((upper[i] - lower[i]) * (upper[cut] + 1) >
                (upper[cut] - lower[cut]) * (upper[i] + 1)) cut = i;
        }
        int mid = (lower[cut] + upper[cut]) / 2;
        Point left_upper = upper, right_lower = lower;
        for (int j = 0; j <= cut; ++j) left_upper[j] = min(left_upper[j], mid);
        for (int j = cut; j < tasks; ++j) right_lower[j] = max(right_lower[j], mid + 1);

        // On the left, boxes whose thresholds exceed its upper bounds cannot help.
        Candidates left;
        left.reserve(candidates.size());
        for (auto [chunk, bits] : candidates) {
            for (int j = cut; j >= 0 && upper[j] > mid && bits; --j)
                bits &= fits[j][mid][chunk];
            if (bits) left.emplace_back(chunk, bits);
        }
        visit(lower, left_upper, left);
        visit(right_lower, upper, candidates);
    }

public:
    Coverage(const vector<Point>& boxes, bool bounded_input)
        : bounded(bounded_input), grid(bounded ? 16 : 32), numerator(bounded ? 229 : 131),
          denominator(bounded ? 264 : 150), budget(scale * numerator / denominator),
          chunks((boxes.size() + 63) / 64) {
        for (int x = 0; x <= maximum; ++x) {
            const int endpoint = max(1, x + int(!bounded));
            reciprocal[x] = scale * grid / endpoint;
            half_reciprocal[x] = scale * grid / (2 * endpoint);
            if (bounded) {
                for (int h : {1, 2, 4, 8, 16})
                    if ((x * h) % grid == 0 && 11 * grid <= x * h && x * h <= 132 * grid)
                        admissible[x] = true;
            }
        }
        for (int j = 0; j < tasks; ++j) {
            for (auto& mask : fits[j]) mask.assign(chunks, 0);
            for (size_t i = 0; i < boxes.size(); ++i) {
                int x = boxes[i][j];
                fits[j][x][i / 64] |= Bits{1} << (i % 64);
            }
            for (int x = 1; x <= maximum; ++x)
                for (size_t c = 0; c < chunks; ++c) fits[j][x][c] |= fits[j][x - 1][c];
        }
    }

    void verify() {
        Point lower, upper;
        int inverse = 2 * numerator;
        lower.fill((tasks * grid * denominator + (bounded ? inverse - 1 : 0)) / inverse);
        upper.fill(18 * grid - 1);
        upper.front() = tasks * grid - 1;
        Candidates all;
        for (size_t i = 0; i < chunks; ++i) all.emplace_back(i, ~Bits{0});
        visit(lower, upper, all);
        cout << "Verified the " << (bounded ? "bounded minimum-eleven" : "minimum-thirteen")
             << " grid in " << checked << " boxes.\n";
    }
};

void verify_input(bool bounded) {
    vector<Point> boxes;
    Point point;
    while (cin >> point[0]) {
        for (int j = 1; j < tasks; ++j) {
            if (!(cin >> point[j])) throw runtime_error("incomplete box");
        }
        if (!is_sorted(point.begin(), point.end()) || point.front() < 0 || point.back() > (bounded ? 18 * 16 : maximum))
            throw runtime_error("invalid grid box");
        boxes.push_back(point);
    }
    if (!cin.eof() || boxes.empty()) throw runtime_error("missing or invalid grid input");
    Coverage(boxes, bounded).verify();
}

int main(int argc, char** argv) {
    try {
        bool bounded = argc == 2 && string(argv[1]) == "--bounded-132";
        if (argc != 1 && !bounded) throw runtime_error("unknown grid selection");
        verify_input(bounded);
    } catch (const exception& error) {
        cerr << error.what() << '\n';
        return 1;
    }
}
