// Check coverage of the folded real-period region by certified monotone boxes.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using namespace std;

constexpr int tasks = 9;
constexpr int grid = 32;
constexpr int maximum = 18 * grid;
using Point = array<int, tasks>;
using Bits = uint64_t;
using Candidates = vector<pair<size_t, Bits>>;

class Coverage {
    static constexpr int64_t scale = 100000000;
    static constexpr int64_t budget = scale * 131 / 150;
    array<int64_t, maximum + 1> reciprocal{}, half_reciprocal{};
    array<array<vector<Bits>, maximum + 1>, tasks> fits;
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

    static bool two_groups(const Point& lower) {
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
        lower.front() = max(lower.front(), lower.back() / 2);
        upper.back() = min(upper.back(), 2 * upper.front() + 1);
        for (int i = 1; i < tasks; ++i) lower[i] = max(lower[i], lower[i - 1]);
        for (int i = tasks - 2; i >= 0; --i) upper[i] = min(upper[i], upper[i + 1]);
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
    explicit Coverage(const vector<Point>& boxes) : chunks((boxes.size() + 63) / 64) {
        for (int x = 0; x <= maximum; ++x) {
            reciprocal[x] = scale * grid / (x + 1);
            half_reciprocal[x] = scale * grid / (2 * (x + 1));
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
        lower.fill(tasks * grid * 150 / (2 * 131));
        upper.fill(maximum - 1);
        upper.front() = tasks * grid - 1;
        Candidates all;
        for (size_t i = 0; i < chunks; ++i) all.emplace_back(i, ~Bits{0});
        visit(lower, upper, all);
        cout << "Verified the minimum-thirteen grid in " << checked << " boxes.\n";
    }
};

void verify_input() {
    vector<Point> boxes;
    Point point;
    while (cin >> point[0]) {
        for (int j = 1; j < tasks; ++j) {
            if (!(cin >> point[j])) throw runtime_error("incomplete box");
        }
        if (!is_sorted(point.begin(), point.end()) || point.front() < 0 || point.back() > maximum)
            throw runtime_error("invalid grid box");
        boxes.push_back(point);
    }
    if (!cin.eof() || boxes.empty()) throw runtime_error("missing or invalid grid input");
    Coverage(boxes).verify();
}

int main() {
    try {
        verify_input();
    } catch (const exception& error) {
        cerr << error.what() << '\n';
        return 1;
    }
}
