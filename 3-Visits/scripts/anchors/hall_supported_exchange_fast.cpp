// Optional acceleration of the exact EDF checks. No floating-point arithmetic.
#include <algorithm>
#include <queue>
#include <vector>
using namespace std;
extern "C" int score(int n, const int* ds, const int* ms) {
    const int T = 3*n;
    vector<pair<int,int>> ws;
    ws.reserve(T);
    for (int i=0; i<n; ++i) {
        int d=ds[i], m=ms[i];
        ws.emplace_back(max(1,m-d),min(d,m-1));
        ws.emplace_back(m,m);
        ws.emplace_back(m+1,min(T,m+d));
    }
    sort(ws.begin(),ws.end());
    priority_queue<int,vector<int>,greater<int>> q;
    int j=0, matched=0;
    for (int t=1; t<=T; ++t) {
        while (j<T && ws[j].first<=t) q.push(ws[j++].second);
        while (!q.empty() && q.top()<t) q.pop();
        if (!q.empty()) { q.pop(); ++matched; }
    }
    return T-matched;
}
