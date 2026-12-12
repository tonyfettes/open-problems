// Candidate calendars for the small-width deficiency-four box certificate.
// Input: one sorted list of deadlines per line. Output: labels in visit order,
// or an empty line when the bounded search finds no calendar.
#include <algorithm>
#include <iostream>
#include <numeric>
#include <sstream>
#include <vector>

struct Search {
    const std::vector<int>& d;
    int n, horizon, remaining_nodes, mode;
    std::vector<int> last, left, word;

    explicit Search(const std::vector<int>& deadlines)
        : d(deadlines), n(d.size()), horizon(3*n), last(n), left(n, 3) {}

    bool feasible(int day) const {
        // The jth pending visit is due by last+j*d, even if all earlier
        // visits use their latest dates. Check cumulative day capacity.
        std::vector<int> counts(horizon+1);
        for (int i = 0; i < n; ++i) {
            for (int j = 1; j <= left[i]; ++j) {
                int due = last[i] + j*d[i];
                if (due < day) return false;
                if (due <= horizon) ++counts[due];
            }
        }
        int needed = 0;
        for (int due = day; due <= horizon; ++due) {
            needed += counts[due];
            if (needed > due-day+1) return false;
        }
        return true;
    }

    bool visit(int day) {
        if (day > horizon) return true;
        if (--remaining_nodes < 0 || !feasible(day)) return false;
        std::vector<int> jobs;
        for (int i = 0; i < n; ++i) {
            if (!left[i]) continue;
            if (i && d[i-1] == d[i] && last[i-1] == last[i] && left[i-1] == left[i]) continue;
            jobs.push_back(i);
        }
        auto priority = [&](int i) {
            int due = last[i]+d[i];
            if (mode == 1) return 4*due + left[i]*d[i];
            if (mode == 2) return 4*due - left[i]*d[i];
            if (mode == 3) return 2*due + left[i]*n;
            return 4*due+left[i];
        };
        std::sort(jobs.begin(),jobs.end(),[&](int a,int b){
            int x = priority(a), y = priority(b);
            return x == y ? a < b : x < y;
        });
        for (int i : jobs) {
            int previous = last[i];
            last[i] = day;
            --left[i];
            word.push_back(i);
            if (visit(day+1)) return true;
            word.pop_back();
            ++left[i];
            last[i] = previous;
            if (remaining_nodes <= 0) break;
        }
        return false;
    }

    bool solve() {
        for (mode = 0; mode < 4; ++mode) {
            remaining_nodes = 350;
            if (visit(1)) return true;
        }
        return false;
    }
};

int main() {
    std::string line;
    while (std::getline(std::cin,line)) {
        std::istringstream input(line);
        std::vector<int> d;
        for (int t; input >> t;) d.push_back(t);
        Search search(d);
        if (search.solve()) {
            for (int i : search.word) std::cout << i << ' ';
        }
        std::cout << std::endl;
    }
}
