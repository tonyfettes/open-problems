// Exact finite-box verification for minimal 3-Visits counterexamples at density <= 9/10.
// Standalone; all pruning bounds and calendar checks use integer arithmetic.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <unordered_set>
#include <string>
#include <random>
using namespace std;
using I = int64_t;
using W = __int128_t;
constexpr I Q=1000000000000LL, C=9*Q/10;
I ceildiv(W x,W y){assert(x>=0&&y>0);return (x+y-1)/y;}
struct Stats { I boxes=0,split=0,density=0,necessary=0,group=0,cut=0,word=0,cache=0,reserve=0,phase=0,pairgroup=0,unresolved=0; } S;
struct Solver {
 int a,n,D; vector<I> down,up,cap; vector<vector<int>> words;
 I limit; int grouping=1; bool abort=false;
 Solver(int a,int n,I limit):a(a),n(n),D(3*n-3),limit(limit){
  down.resize(D+1);up.resize(D+1);for(int d=1;d<=D;d++){down[d]=Q/d;up[d]=ceildiv(Q,d);}
  cap.resize(n+1);cap[n]=C;
  for(int i=n-1;i>=1;i--)cap[i]=ceildiv(W(cap[i+1])*27*i,27*i+10);
 }
 // Upper bound on minimum grouped density, using ceilings for every reciprocal.
 // Equal deadlines never need splitting. Monotone lower envelope of lines.
 struct Line {I m,b; I at(int x)const{return m*x+b;}};
 I group_cost(const vector<int>& d){
  vector<Line> q; q.reserve(n);size_t head=0;I f=0;
  for(int j=0;j<n;){
   Line z{up[d[j]],f+up[d[j]]*(1-j)};
   // Slopes strictly decreasing except for fixed-point ties (keep smaller intercept).
   if(q.size()>head&&q.back().m==z.m){
    if(q.back().b<=z.b)goto query;
    q.pop_back();
   }
   while(q.size()>=head+2){auto x=q[q.size()-2],y=q.back();
    if(W(y.b-x.b)*(y.m-z.m)>=W(z.b-y.b)*(x.m-y.m))q.pop_back();else break;
   }
   q.push_back(z);
   query: int i=j+1;while(i<n&&d[i]==d[j])++i;
   while(q.size()>head+1&&q[head+1].at(i)<=q[head].at(i))++head;
   f=q[head].at(i);j=i;
  }
  return f;
 }
 bool group(const vector<int>& d){
  if(!grouping)return false;
  I s=0;for(int x:d){s+=up[x];if(s>Q)return false;}
  return group_cost(d)<=Q;
 }
 // Exact dynamic program for a FIXED extra-mass capacity s.
 // Each group costs m/d rather than (m+1)/d. Group j may start at d
 // only when s*d >= 2j-1. DP arithmetic uses upper reciprocal bounds.
 // Use the same monotone line envelope as group_cost, now one layer per j.
 I pair_cost(const vector<int>& d,I slack){
  const I INF=100*Q*n;vector<int> starts{0};
  for(int i=1;i<n;i++)if(d[i]!=d[i-1])starts.push_back(i);
  starts.push_back(n);int B=int(starts.size())-1;
  vector<I> prev(B+1,INF),next(B+1,INF);prev[0]=0;I best=INF;
  for(int j=1;j<=B&&W(2*j-1)*Q<=W(slack)*d.back();j++){
   fill(next.begin(),next.end(),INF);vector<Line> q;size_t head=0;
   for(int b=0;b<B;b++){
    int k=starts[b],i=starts[b+1];
    if(prev[b]!=INF&&W(slack)*d[k]>=W(2*j-1)*Q){
     Line z{up[d[k]],prev[b]-up[d[k]]*k};
     if(q.size()>head&&q.back().m==z.m){if(q.back().b<=z.b)goto query_pair;q.pop_back();}
     while(q.size()>=head+2){auto x=q[q.size()-2],y=q.back();
      if(W(y.b-x.b)*(y.m-z.m)>=W(z.b-y.b)*(x.m-y.m))q.pop_back();else break;
     }
     q.push_back(z);
    }
    query_pair:
    if(q.size()>head){while(q.size()>head+1&&q[head+1].at(i)<=q[head].at(i))++head;next[b+1]=q[head].at(i);}
   }
   best=min(best,next[B]);prev.swap(next);
  }
  return best;
 }
 bool pair_group(const vector<int>& d){
  if(grouping<2)return false;
  I rho=0;for(int x:d)rho+=up[x];
  if(rho>Q-up[d.front()])return false;
  vector<I> ss{up[d.front()],Q-rho};
  for(int k:{25,30,35,40,45,50,55,60,65,70,75,80,85,90,95,100,110,120,140,160})ss.push_back(k*Q/1000);
  for(I s:ss)if(s>=up[d.front()]&&s<=Q-rho&&pair_cost(d,s)<=Q-s)return true;
  return false;
 }
 // Exact replay: determine sorted minimum required deadlines of a constructed word.
 vector<int> requirements(const vector<int>& w){
  if(int(w.size())!=3*n)throw runtime_error("word length");
  vector<int> last(n),cnt(n),r(n);
  for(int t=1;t<=3*n;t++){int j=w[t-1];if(j<0||j>=n||++cnt[j]>3)throw runtime_error("bad word");r[j]=max(r[j],t-last[j]);last[j]=t;}
  for(int c:cnt)if(c!=3)throw runtime_error("visit count");
  sort(r.begin(),r.end());return r;
 }
 bool dominates(const vector<int>& r,const vector<int>& l){for(int j=0;j<n;j++)if(r[j]>l[j])return false;return true;}
 bool cached(const vector<int>& l){for(const auto& r:words)if(dominates(r,l))return true;return false;}
 void remember(vector<int> r){
  for(auto& x:words)if(dominates(x,r))return;
  words.erase(remove_if(words.begin(),words.end(),[&](const auto& x){return dominates(r,x);}),words.end());
  if(words.size()>=1024)words.erase(words.begin());
  words.push_back(move(r));
 }
 bool greedy(const vector<int>& d){
  // Different priorities propose words only. Any accepted word is independently replayed.
  mt19937 rng(773+n*83+a);
  for(int mode=0;mode<16;mode++){
   vector<int> due=d,rem(n,3),w;w.reserve(3*n);bool ok=true;
   for(int t=1;t<=3*n;t++){
    int best=-1;I score=0;
    for(int j=0;j<n;j++)if(rem[j]){
     if(due[j]<t){ok=false;break;}
     I z;
     switch(mode){case 0:z=I(due[j])*100000+d[j];break;
      case 1:z=I(due[j])*100000-d[j];break;
      case 2:z=I(due[j])*100000-1000*rem[j]+d[j];break;
      case 3:z=I(due[j])*100000+1000*rem[j]+d[j];break;
      default:z=I(due[j])*100000+I(rng()%((mode-3)*25000+1));}
     if(best<0||z<score){best=j;score=z;}
    }
    if(!ok||best<0){ok=false;break;}w.push_back(best);--rem[best];due[best]=t+d[best];
   }
   if(ok){auto r=requirements(w);if(!dominates(r,d))throw runtime_error("greedy replay");remember(move(r));return true;}
  }return false;
 }
 // Bounded search proposes a word; failure never certifies infeasibility.
 bool search_word(const vector<int>& d, int budget){
  vector<int> due=d,rem(n,3),w;w.reserve(3*n);
  unordered_set<string> seen;
  auto dfs=[&](auto&& self,int t)->bool{
   if(t>3*n)return true;
   if(--budget<0)return false;
   vector<int> candidates; vector<array<int,3>> state;
   for(int j=0;j<n;j++)if(rem[j]){if(due[j]<t)return false;candidates.push_back(j);state.push_back({d[j],rem[j],due[j]-t});}
   sort(state.begin(),state.end());string key;key.reserve(state.size()*6);
   for(auto z:state)for(int v:z){key.push_back(char(v&255));key.push_back(char((v>>8)&255));}
   if(!seen.insert(key).second)return false;
   sort(candidates.begin(),candidates.end(),[&](int i,int j){if(due[i]!=due[j])return due[i]<due[j];if(rem[i]!=rem[j])return rem[i]>rem[j];return d[i]<d[j];});
   for(int j:candidates){int need=0,deadline=due[j];for(int k:candidates)if(due[k]<=deadline)need+=min(rem[k],1+(deadline-due[k])/d[k]);if(need>deadline-t+1)return false;}
   int pd=-1,pr=-1,ps=-1;
   for(int j:candidates){if(d[j]==pd&&rem[j]==pr&&due[j]==ps)continue;pd=d[j];pr=rem[j];ps=due[j];
    int prev=due[j];due[j]=t+d[j];--rem[j];w.push_back(j);
    if(self(self,t+1))return true;
    w.pop_back();++rem[j];due[j]=prev;if(budget<0)return false;
   }return false;
  };
  if(!dfs(dfs,1))return false;
  auto r=requirements(w);if(!dominates(r,d))throw runtime_error("search replay");remember(move(r));return true;
 }
 // Maximize transformed suffix density with linear upper chords.
 // Fill relaxed reciprocal capacities in decreasing slope order. All reciprocal
 // and slope product roundings are outward; no floating point is used.
 bool prefix_cut(const vector<int>& l,const vector<int>& u,I total){
  I budget=C-total; if(budget<0)return false;
  for(int i=1;i<n;i++){
   int shift=3*i;if(l[i]<=shift)continue;
   I cost=0;
   for(int j=i;j<n;j++){cost+=up[u[j]-shift];if(cost>C)break;}
   if(cost>C)continue;
   I left=budget;
   for(int j=i;j<n&&left>0;j++){
    int x=l[j],y=u[j];if(x==y)continue;
    I m=min(left,up[x]-down[y]);left-=m;
    cost+=ceildiv(W(m)*x*y,W(x-shift)*(y-shift));if(cost>C)break;
   }
   if(cost<=C)return true;
  }return false;
 }
 // Balanced periodic reservations for m equal shortest deadlines a.
 // Only first 3 visits to each reserved label are retained. A length-e window
 // loses at most min(3m,ceil(em/a)) days. The virtual instance is smaller.
 bool reservation(const vector<int>& l,const vector<int>& u){
  // Every one of the first m labels can use deadline a, even if its real
  // deadline is greater. Charge only a lower bound on their REAL density.
  I prefix=0;
  for(int m=1;m<min(a,n);m++){
   prefix+=down[u[m-1]];
   if(prefix>C)break;
   // Cheap heuristic: do not try a broad group with very little density.
   if(W(prefix)*a*5<W(m)*Q*3)continue;
   // Upper bound via f(e)-lambda/e, with lambda chosen from a short rational list.
   // f(e) is increasing as 1/e increases between jumps of the reserved count.
   for(int lam: {100,105,110,115,120,130,150,200}){
    I cost=ceildiv(W(C-prefix)*lam,100);
    for(int j=m;j<n;j++){
     I mx=numeric_limits<I>::min();
     // On intervals of fixed h, f-lambda/e is convex in 1/e. Check endpoints
     // and both sides of every jump in h (there are at most 3m).
     auto test=[&](int e){if(e<l[j]||e>u[j])return;int h=min(3*m,int(ceildiv(W(e)*m,a)));if(e<=h){mx=2*Q;return;}mx=max(mx,up[e-h] - I(W(lam)*down[e]/100));};
     test(l[j]);test(u[j]);
     for(int h=1;h<3*m;h++){int e=h*a/m;test(e);test(e+1);}
     cost+=mx;
    }
    if(cost<=C)return true;
   }
  }return false;
 }
 // Retiring-column lemma: tighten selected virtual deadlines by p in [0,3].
 // Each nonzero risk counts an upper bound on forbidden phases, uniformly
 // over the entire box. A tiny knapsack minimizes an upper density bound.
 bool phase(const vector<int>& l,const vector<int>& u){
  const int R=a-2,T=3*(n-1);const I inf=10*Q;
  for(int lam:{100,105,110,115,120,130,150}){
   vector<I> dp(R+1,inf);dp[0]=0;
   for(int j=1;j<n;j++){
    vector<I> next(R+1,inf);
    for(int p=1;p<=3;p++){
     if(l[j]<=p)continue;
     int s=u[j]-p*a;if(p<3&&s>a-1)continue;
     int risk=p==3?0:min(3-p,T/(l[j]-p))*max(0,s);
     if(risk>R)continue;
     I cost=max(up[l[j]-p]-I(W(lam)*down[l[j]]/100),up[u[j]-p]-I(W(lam)*down[u[j]]/100));
     for(int k=0;k+risk<=R;k++)if(dp[k]!=inf)next[k+risk]=min(next[k+risk],dp[k]+cost);
    }
    dp.swap(next);
   }
   I val=*min_element(dp.begin(),dp.end());
   if(val!=inf&&ceildiv(W(C-down[a])*lam,100)+val<=C)return true;
  }
  return false;
 }
 // Exact necessary bounds on a minimum-task counterexample at cap C.
 // In addition to the total density constraint, use prefix splitting and the
 // backward product bound R_i < C*prod_{j=i}^{n-1}(27j/(27j+10)).
 int propagate(vector<int>& l,vector<int>& u,I& total){
  for(int pass=0;pass<5;pass++){
   bool changed=false;
   for(int j=1;j<n;j++)if(l[j]<l[j-1]){l[j]=l[j-1];changed=true;}
   for(int j=n-2;j>=0;j--)if(u[j]>u[j+1]){u[j]=u[j+1];changed=true;}
   vector<I> p(n+1);for(int j=0;j<n;j++){if(l[j]>u[j])return 1;p[j+1]=p[j]+down[u[j]];}
   total=p[n];if(total>C)return 2;
   for(int i=1;i<=n;i++)if(p[i]>cap[i])return 1;
   for(int i=1;i<n;i++){
    int v=int(min<W>(D,(W(3)*C*i-1)/p[i]));
    if(v<u[i]){u[i]=v;changed=true;if(v<l[i])return 1;}
   }
   // The old prefix array is a valid lower bound even after u shrinks.
   for(int j=1;j<n;j++){
    int lo=l[j],hi=u[j];
    auto possible=[&](int d){
     I prefix=0;
     // Use freshly tightened u; p[n]-p[j+1] remains a lower bound on the suffix.
     for(int t=0;t<=j;t++){prefix+=down[min(d,u[t])];if(prefix>cap[t+1])return false;}
     return prefix+p[n]-p[j+1]<=C;
    };
    if(!possible(hi))return 2;
    while(lo<hi){int mid=(lo+hi)/2;if(possible(mid))hi=mid;else lo=mid+1;}
    if(lo>l[j]){l[j]=lo;changed=true;}
   }
   if(!changed)break;
  }
  for(int j=1;j<n;j++)l[j]=max(l[j],l[j-1]);
  for(int j=n-2;j>=0;j--)u[j]=min(u[j],u[j+1]);
  total=0;for(int j=0;j<n;j++){if(l[j]>u[j])return 1;total+=down[u[j]];}return total>C?2:0;
 }
 bool solve(vector<int> l,vector<int> u){
  if(S.boxes>=limit){abort=true;return false;}++S.boxes;
  I total=0;int p=propagate(l,u,total);if(p==1){++S.necessary;return true;}if(p==2){++S.density;return true;}
  if(cached(l)){++S.cache;return true;}
  if(group(l)){++S.group;return true;}
  if(pair_group(l)){++S.pairgroup;return true;}
  if(prefix_cut(l,u,total)){++S.cut;return true;}
  if(reservation(l,u)){++S.reserve;return true;}
  if(phase(l,u)){++S.phase;return true;}
  I rho=0;for(int d:l)rho+=down[d];
  if(rho<=Q+Q/20&&greedy(l)){++S.word;return true;}
  int best=-1;I score=0;
  for(int j=1;j<n;j++)if(l[j]<u[j]){I z=up[l[j]]-down[u[j]];if(z>score){score=z;best=j;}}
  if(best<0&&search_word(l,200000)){++S.word;return true;}
  if(best<0){++S.unresolved;cerr<<"UNRESOLVED a="<<a<<" n="<<n<<" d=";for(int x:l)cerr<<x<<',';cerr<<'\n';return false;}
  ++S.split;
  int mid=(l[best]+u[best])/2;
  auto low=l,high=u;for(int j=best;j>=0&&high[j]>mid;j--)high[j]=mid;
  if(!solve(move(low),move(high)))return false;
  for(int j=best;j<n&&l[j]<=mid;j++)l[j]=mid+1;
  return solve(move(l),move(u));
 }
 bool root(){
  vector<int> l(n,a),u(n);u[0]=a;for(int j=1;j<n;j++)u[j]=n+2*(j+1)-3;
  // Existing density-one theorem when at most one d_i < n-1.
  u[1]=min(u[1],n-2);return solve(move(l),move(u));
 }
};
void report(int a,int n,const char* status){cout<<a<<','<<n<<','<<status<<','<<S.boxes<<','<<S.split<<','<<S.density<<','<<S.necessary<<','<<S.group<<','<<S.cut<<','<<S.word<<','<<S.cache<<','<<S.reserve<<','<<S.phase<<','<<S.unresolved<<','<<S.pairgroup<<'\n'<<flush;}
int main(int argc,char**argv){
 if(argc==2&&string(argv[1])=="--self-test"){
  mt19937 rng(20261212);
  for(int t=0;t<20000;t++){int n=8+rng()%120;Solver s(6,n,1000);vector<int>d(n);for(int&v:d)v=1+rng()%s.D;sort(d.begin(),d.end());
   vector<I>f(n+1,10*Q*n);f[0]=0;for(int i=1;i<=n;i++)for(int j=0;j<i;j++)f[i]=min(f[i],f[j]+s.up[d[j]]*(i-j+1));
   if(s.group_cost(d)!=f[n])throw runtime_error("grouping hull differs from quadratic DP");}
  for(int t=0;t<4000;t++){int n=8+rng()%45;Solver s(6,n,1000);vector<int>d(n);for(int&v:d)v=1+rng()%s.D;sort(d.begin(),d.end());I slack=(1+rng()%400)*Q/1000;const I INF=100*Q*n;
   vector<I> f(n+1,INF),g(n+1,INF);f[0]=0;I best=INF;
   for(int j=1;j<=n&&W(2*j-1)*Q<=W(slack)*d.back();j++){
    fill(g.begin(),g.end(),INF);for(int i=1;i<=n;i++)for(int k=0;k<i;k++)if(f[k]!=INF&&W(slack)*d[k]>=W(2*j-1)*Q)g[i]=min(g[i],f[k]+s.up[d[k]]*(i-k));
    best=min(best,g[n]);f.swap(g);
   }
   if(s.pair_cost(d,slack)!=best)throw runtime_error("pair-group hull differs from quadratic DP");
  }
  cout<<"20000 uniform and 4000 paired grouping comparisons passed\n";return 0;
 }
 if(argc<2||argc>5){cerr<<"usage: check_density_09 MINIMUM [TASK_COUNT=0] [BOX_LIMIT=1000000] [GROUPING=1]\n";return 2;}
 int a=stoi(argv[1]),n0=argc>2?stoi(argv[2]):0;I limit=argc>3?stoll(argv[3]):1000000;int grouping=argc>4?stoi(argv[4]):1;if(grouping<0||grouping>2)return 2;
 if(a<6||a>190||limit<=0)return 2;
 int maxn=(21*a-1)/5;if(n0&&(n0<a+2||n0>maxn))return 2;
 cout<<"a,n,status,boxes,split,density,necessary,group,cut,word,cache,reserve,phase,unresolved,pairgroup\n";
 for(int n=n0?n0:a+2;n<=(n0?n0:maxn);n++){S={};Solver s(a,n,limit);s.grouping=grouping;bool ok=s.root();report(a,n,ok?"closed":s.abort?"limit":"unresolved");if(!ok)return 1;}
}
