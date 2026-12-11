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
constexpr int maximum = 18 * 64;
using Point = array<int, tasks>;
using Bits = uint64_t;
using Candidates = vector<pair<size_t, Bits>>;

struct Mode {
    string label;
    bool bounded;
    bool exact_depth0;
    int grid;
    int min_deadline;
    int max_deadline;
    int numerator;
    int denominator;
};

struct ExactWitness {
    Point raw_b2, raw_b1;
    Point b2_sorted, b_full_sorted;
};

bool exact_witness_covers_box(const ExactWitness& w, const Point& lower, const Point& upper, int min_d) {
    for (int j = 0; j < tasks; ++j) if (w.b2_sorted[j] > lower[j]) return false;
    array<int, tasks> adj{};
    for (int r = 0; r < tasks; ++r) {
        int mask = 0;
        for (int j = 0; j < tasks; ++j) {
            if (lower[j] < w.raw_b2[r]) continue;
            int first_int = max(min_d * 16, ((lower[j] + 15) / 16) * 16);
            if (first_int <= upper[j] && first_int < w.raw_b1[r]) continue;
            mask |= (1 << j);
        }
        if (!mask) return false;
        adj[r] = mask;
    }
    int match_to[tasks];
    fill(begin(match_to), end(match_to), -1);
    for (int r = 0; r < tasks; ++r) {
        int seen = 0;
        auto augment = [&](auto& self, int u) -> bool {
            int mask = adj[u] & ~seen;
            while (mask) {
                int j = __builtin_ctz(mask);
                mask &= mask - 1;
                seen |= (1 << j);
                if (match_to[j] == -1 || self(self, match_to[j])) {
                    match_to[j] = u;
                    return true;
                }
            }
            return false;
        };
        if (!augment(augment, r)) return false;
    }
    return true;
}

class Coverage {
    static constexpr int64_t scale = 100000000;
    static constexpr int64_t lemma12_cap = (scale * 17) / 20;
    const Mode mode;
    const int limit;
    const int64_t budget;
    const vector<ExactWitness> exact_wits;
    const vector<Point> exceptions;
    array<int64_t, maximum + 1> reciprocal{}, half_reciprocal{}, ceil_reciprocal{};
    array<array<vector<Bits>, maximum + 1>, tasks> fits, fits_full;
    array<bool, maximum + 1> admissible{};
    size_t chunks;
    uint64_t checked = 0;

    // Reciprocals in `possible` round down so exceeding budget rules out even the upper corner.
    bool possible(const Point& upper, int i = -1, int cap = 0) const {
        int64_t potential = 0, predecessor = 0;
        for (int j = 0; j < tasks; ++j) {
            int index = j <= i ? min(upper[j], cap) : upper[j];
            if (j < tasks - 1) potential += reciprocal[index];
            predecessor += j == 0 ? half_reciprocal[index] : reciprocal[index];
        }
        return potential <= budget && predecessor <= budget;
    }

    // Reciprocals in `lemma12_covered` round up so meeting 17/20 holds at the lower corner.
    bool lemma12_covered(const Point& lower, int i = -1, int floor_val = 0) const {
        if (!mode.exact_depth0 || lower[0] < 4 * mode.grid) return false;
        int64_t upper_potential = 0;
        for (int j = 0; j < tasks - 1; ++j) {
            int index = (j >= i && i != -1) ? max(lower[j], floor_val) : lower[j];
            upper_potential += ceil_reciprocal[index];
        }
        return upper_potential <= lemma12_cap;
    }

    bool two_groups(const Point& lower) const {
        for (int k = 1; k < tasks; ++k) {
            if (k * mode.grid * lower[k] + (tasks - k) * mode.grid * lower[0] <= lower[k] * lower[0])
                return true;
        }
        return false;
    }

    bool contains(const Point& lower, const Point& upper, const Candidates& candidates) const {
        constexpr Point order{0, 8, 4, 2, 6, 1, 3, 5, 7};
        if (!mode.exact_depth0) {
            for (auto [chunk, bits] : candidates) {
                for (int j : order) {
                    bits &= fits[j][lower[j]][chunk];
                    if (!bits) break;
                }
                if (bits) return true;
            }
            return false;
        }
        bool no_int = true;
        for (int j = 0; j < tasks; ++j) {
            if (max(mode.min_deadline * 16, ((lower[j] + 15) / 16) * 16) <= upper[j]) {
                no_int = false;
                break;
            }
        }
        for (auto [chunk, bits] : candidates) {
            Bits b = bits;
            for (int j : order) {
                b &= fits[j][lower[j]][chunk];
                if (!b) break;
            }
            if (!b) continue;
            if (no_int) return true;
            Bits bf = b;
            for (int j : order) {
                bf &= fits_full[j][lower[j]][chunk];
                if (!bf) break;
            }
            if (bf) return true;
            int tries = (lower == upper) ? 64 : 8;
            while (b && tries-- > 0) {
                int bit = __builtin_ctzll(b);
                size_t idx = chunk * 64 + bit;
                if (idx < exact_wits.size()
                    && exact_witness_covers_box(exact_wits[idx], lower, upper, mode.min_deadline))
                    return true;
                b &= b - 1;
            }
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
        if (mode.exact_depth0 && lower[0] >= 4 * mode.grid) {
            for (int i = tasks - 2; i >= 0; --i) {
                int low = lower[i];
                int high = i == tasks - 2 ? upper[i] : min(upper[i], upper[i + 1]);
                if (lemma12_covered(lower, i, low)) return;
                if (low < high && lemma12_covered(lower, i, high)) {
                    int lo = low, hi = high - 1;
                    while (lo < hi) {
                        int mid = (lo + hi + 1) / 2;
                        if (lemma12_covered(lower, i, mid)) hi = mid - 1;
                        else lo = mid;
                    }
                    upper[i] = lo;
                }
            }
        }
        lower.front() = max(lower.front(), (lower.back() + int(mode.bounded)) / 2);
        upper.back() = min(upper.back(), 2 * upper.front() + int(!mode.bounded));
        for (int i = 1; i < tasks; ++i) lower[i] = max(lower[i], lower[i - 1]);
        for (int i = tasks - 2; i >= 0; --i) upper[i] = min(upper[i], upper[i + 1]);
        if (mode.bounded) {
            for (int i = 0; i < tasks; ++i) {
                while (lower[i] <= upper[i] && !admissible[lower[i]]) ++lower[i];
                while (lower[i] <= upper[i] && !admissible[upper[i]]) --upper[i];
            }
        }
        for (int i = 0; i < tasks; ++i) if (lower[i] > upper[i]) return;
        if (mode.exact_depth0) {
            int min_lo = mode.min_deadline * mode.grid;
            int min_hi = (mode.min_deadline + 1) * mode.grid;
            if (lower.back() > min_hi) {
                bool has_min = false;
                for (int i = 0; i < tasks; ++i) {
                    if ((lower[i] <= min_lo && min_lo <= upper[i])
                        || (lower[i] <= min_hi && min_hi <= upper[i])) {
                        has_min = true;
                        break;
                    }
                }
                if (!has_min) return;
            }
        }
        if (lemma12_covered(lower) || two_groups(lower) || contains(lower, upper, candidates)) return;
        if (lower == upper) {
            if (binary_search(exceptions.begin(), exceptions.end(), lower)) return;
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

    void init_tables(const vector<Point>& boxes, const vector<Point>& full_boxes) {
        for (int x = 0; x <= limit; ++x) {
            const int endpoint = max(1, x + int(!mode.bounded));
            reciprocal[x] = scale * mode.grid / endpoint;
            half_reciprocal[x] = scale * mode.grid / (2 * endpoint);
            ceil_reciprocal[x] = (scale * mode.grid + endpoint - 1) / endpoint;
            if (mode.bounded) {
                for (int h = 1; h <= mode.grid; h *= 2) {
                    if ((x * h) % mode.grid == 0
                        && mode.min_deadline * mode.grid <= x * h
                        && x * h <= mode.max_deadline * mode.grid)
                        admissible[x] = true;
                }
            }
        }
        for (int j = 0; j < tasks; ++j) {
            for (int x = 0; x <= limit; ++x) fits[j][x].assign(chunks, 0);
            for (size_t i = 0; i < boxes.size(); ++i)
                fits[j][boxes[i][j]][i / 64] |= Bits{1} << (i % 64);
            for (int x = 1; x <= limit; ++x)
                for (size_t c = 0; c < chunks; ++c) fits[j][x][c] |= fits[j][x - 1][c];
            if (mode.exact_depth0) {
                for (int x = 0; x <= limit; ++x) fits_full[j][x].assign(chunks, 0);
                for (size_t i = 0; i < full_boxes.size(); ++i)
                    fits_full[j][full_boxes[i][j]][i / 64] |= Bits{1} << (i % 64);
                for (int x = 1; x <= limit; ++x)
                    for (size_t c = 0; c < chunks; ++c) fits_full[j][x][c] |= fits_full[j][x - 1][c];
            }
        }
    }

public:
    Coverage(const Mode& m, const vector<Point>& boxes)
        : mode(m), limit(18 * m.grid), budget(scale * m.numerator / m.denominator),
          chunks((boxes.size() + 63) / 64) {
        init_tables(boxes, {});
    }

    Coverage(const Mode& m, vector<ExactWitness> wits, vector<Point> ex)
        : mode(m), limit(18 * m.grid), budget(scale * m.numerator / m.denominator),
          exact_wits(move(wits)), exceptions(move(ex)), chunks((exact_wits.size() + 63) / 64) {
        vector<Point> b2s, bfs;
        b2s.reserve(exact_wits.size());
        bfs.reserve(exact_wits.size());
        for (const auto& w : exact_wits) {
            b2s.push_back(w.b2_sorted);
            bfs.push_back(w.b_full_sorted);
        }
        init_tables(b2s, bfs);
    }

    void verify() {
        Point lower, upper;
        int inverse = 2 * mode.numerator;
        lower.fill((tasks * mode.grid * mode.denominator + (mode.bounded ? inverse - 1 : 0)) / inverse);
        upper.fill(18 * mode.grid - 1);
        upper.front() = tasks * mode.grid - 1;
        Candidates all;
        for (size_t i = 0; i < chunks; ++i) all.emplace_back(i, ~Bits{0});
        visit(lower, upper, all);
        cout << "Verified the " << mode.label << " grid in " << checked << " boxes.\n";
    }
};

Mode parse_mode(int argc, char** argv) {
    if (argc == 1)
        return {"minimum-thirteen", false, false, 32, 13, 0, 131, 150};
    if (argc == 2) {
        string flag = argv[1];
        if (flag == "--bounded-132")
            return {"bounded minimum-eleven", true, false, 16, 11, 132, 229, 264};
        if (flag == "--bounded-7-83")
            return {"bounded [7, 83]", true, true, 16, 7, 83, 3029, 3486};
        if (flag == "--bounded-9-99")
            return {"bounded [9, 99]", true, true, 16, 9, 99, 1205, 1386};
        if (flag == "--bounded-11-119")
            return {"bounded [11, 119]", true, true, 16, 11, 119, 623, 714};
        if (flag == "--bounded-13-278")
            return {"bounded [13, 278]", true, false, 32, 13, 278, 2561, 2919};
        if (flag == "--bounded-33-650")
            return {"bounded [33, 650]", true, false, 64, 33, 650, 11981, 13650};
        if (flag == "--unbounded-66")
            return {"minimum-66", false, false, 32, 66, 0, 7, 8};
        if (flag == "--unbounded-118")
            return {"minimum-118", false, false, 32, 118, 0, 4049, 4620};
    }
    throw runtime_error("unknown grid selection");
}

void verify_input(const Mode& mode) {
    const int limit = 18 * mode.grid;
    if (mode.exact_depth0) {
        vector<ExactWitness> wits;
        vector<Point> exceptions;
        string token;
        while (cin >> token) {
            if (token == "E") {
                Point pt{};
                for (int j = 0; j < tasks; ++j) {
                    if (!(cin >> pt[j])) throw runtime_error("incomplete exception point");
                }
                if (!is_sorted(pt.begin(), pt.end()) || pt.front() < 0 || pt.back() > limit)
                    throw runtime_error("invalid exception point");
                exceptions.push_back(pt);
                continue;
            }
            ExactWitness w{};
            w.raw_b2[0] = stoi(token);
            if (!(cin >> w.raw_b1[0])) throw runtime_error("incomplete witness pair");
            for (int j = 1; j < tasks; ++j) {
                if (!(cin >> w.raw_b2[j] >> w.raw_b1[j]))
                    throw runtime_error("incomplete witness pair");
            }
            for (int j = 0; j < tasks; ++j) {
                if (w.raw_b2[j] < 0 || w.raw_b1[j] < 0 || w.raw_b2[j] > limit || w.raw_b1[j] > limit)
                    throw runtime_error("invalid grid box");
                w.b_full_sorted[j] = max(w.raw_b2[j], w.raw_b1[j]);
            }
            w.b2_sorted = w.raw_b2;
            sort(w.b2_sorted.begin(), w.b2_sorted.end());
            sort(w.b_full_sorted.begin(), w.b_full_sorted.end());
            wits.push_back(w);
        }
        if (!cin.eof() || wits.empty()) throw runtime_error("missing or invalid grid input");
        sort(exceptions.begin(), exceptions.end());
        Coverage(mode, move(wits), move(exceptions)).verify();
        return;
    }

    vector<Point> boxes;
    Point point;
    while (cin >> point[0]) {
        for (int j = 1; j < tasks; ++j) {
            if (!(cin >> point[j])) throw runtime_error("incomplete box");
        }
        if (!is_sorted(point.begin(), point.end()) || point.front() < 0 || point.back() > limit)
            throw runtime_error("invalid grid box");
        boxes.push_back(point);
    }
    if (!cin.eof() || boxes.empty()) throw runtime_error("missing or invalid grid input");
    Coverage(mode, boxes).verify();
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    try {
        verify_input(parse_mode(argc, argv));
    } catch (const exception& error) {
        cerr << error.what() << '\n';
        return 1;
    }
}
