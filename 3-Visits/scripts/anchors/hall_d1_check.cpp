// Exact D=1 exchange-graph diagnostics. Compile: c++ -O3 -std=c++17 hall_d1_check.cpp -o hall_d1_check
// Run: ./hall_d1_check 4    (all effective profiles n=2..4); ./hall_d1_check 5 minimal (minimal effective profiles at n=5)
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <queue>
#include <vector>
using namespace std;
struct State {int code,D,K=0,P=0,H=0,ck=0,cp=0,ch=0;};
struct Stats {long long states=0,miss=0; int longest=0; bool shown=false;};
const vector<string> names={"all moves","unit moves","K labels","P labels","H labels","K or strict H shrink","K or strict P shrink","K or H shrink or P shrink"};
bool minimal_only=false;
int n,T,cap; long long profiles,states,ones,singletons,nonprefix,leftPstable,leftAllstable,lateLabels,stableThird,stableEarlyFirst,earlyFirstDirect,coreEndsPrefixDirect; vector<int> ds; vector<Stats> stat;
vector<pair<int,int>> windows(int code){vector<pair<int,int>> w;for(int i=0;i<n;i++){int d=ds[i],m=(code>>(4*i))&15;w.emplace_back(max(1,m-d),min(d,m-1));w.emplace_back(m,m);w.emplace_back(m+1,min(T,m+d));}return w;}
int matching_rank(vector<pair<int,int>> w,int excluded=0){sort(w.begin(),w.end());priority_queue<int,vector<int>,greater<int>> q; int j=0,matched=0;for(int t=1;t<=T;t++){while(j<(int)w.size()&&w[j].first<=t)q.push(w[j++].second);while(!q.empty()&&q.top()<t)q.pop();if(!(excluded&(1<<(t-1)))&&!q.empty()){q.pop();matched++;}}return matched;}
int deficiency(const vector<pair<int,int>>& w){return (int)w.size()-matching_rank(w);}
int mask(int a,int b){return ((1<<b)-1)^((1<<(a-1))-1);}
State make(int code){auto w=windows(code);State s{code,deficiency(w)};if(s.D!=1)return s;int h[16][16]={},f[17]={},r[17]={};s.K=(1<<T)-1;for(int a=1;a<=T;a++)for(int b=a;b<=T;b++){int z=-(b-a+1);for(auto [l,u]:w)z+=a<=l&&u<=b;h[a][b]=z;if(z>0){assert(z==1);s.K&=mask(a,b);s.P|=mask(a,b);}}
assert(s.K&&s.P);for(int b=1;b<=T;b++){f[b]=f[b-1];for(int a=1;a<=b;a++)f[b]=max(f[b],f[a-1]+h[a][b]);}for(int a=T;a>=1;a--){r[a]=r[a+1];for(int b=a;b<=T;b++)r[a]=max(r[a],h[a][b]+r[b+1]);}assert(f[T]==1&&r[1]==1);
for(int a=1;a<=T;a++)for(int b=a;b<=T;b++)if(f[a-1]+h[a][b]+r[b+1]==1)s.H|=mask(a,b);
// The adjacent slots of the positive span P are outside H.
int left=__builtin_ctz((unsigned)s.P)+1,right=32-__builtin_clz((unsigned)s.P);if(left>1)assert(!(s.H&(1<<(left-2))));if(right<T)assert(!(s.H&(1<<right)));
for(int j=0;j<T;j++){int z=mask(w[j].first,w[j].second),i=j/3;if(!(z&~s.K))s.ck|=1<<i;if(!(z&~s.P))s.cp|=1<<i;if(!(z&~s.H))s.ch|=1<<i;}return s;}
int canon(int code){int a[5];for(int i=0;i<n;i++)a[i]=(code>>(4*i))&15;for(int i=0,j;i<n;i=j){for(j=i+1;j<n&&ds[j]==ds[i];j++);sort(a+i,a+j);}int out=0;for(int i=0;i<n;i++)out|=a[i]<<(4*i);return out;}
void gen(int i,int used,int code,vector<State>&v){if(i==n){v.push_back(make(code));return;}int lo=(i&&ds[i]==ds[i-1])?1+((code>>(4*(i-1)))&15):2;for(int t=lo;t<=min(2*ds[i],T-1);t++)if(!(used&(1<<t)))gen(i+1,used|(1<<t),code|(t<<(4*i)),v);}
void printtuple(int code){cout<<"(";for(int i=0;i<n;i++)cout<<(i?",":"")<<((code>>(4*i))&15);cout<<")";}
void run(){profiles++;vector<State> v;gen(0,0,0,v);states+=v.size();vector<int> id(1<<(4*n),-1);vector<int> pos;for(int i=0;i<(int)v.size();i++){id[v[i].code]=i;if(v[i].D==1)pos.push_back(i);}ones+=pos.size();
for(int k:pos){auto a=v[k];if(__builtin_popcount((unsigned)a.P)!=1)continue;singletons++;int t=__builtin_ctz((unsigned)a.P)+1;assert(t>=3);int i=-1,j=-1;for(int x=0;x<n;x++){int m=(a.code>>(4*x))&15;assert(m!=t-1);if(m==t)i=x;if(ds[x]==t&&m==2*t)j=x;}assert(i>=0&&j>=0&&i!=j);int c=canon((a.code&~(15<<(4*i)))|((t-1)<<(4*i)));assert(id[c]>=0&&v[id[c]].D<=1);}
vector<vector<pair<int,int>>> back(v.size());vector<int> seeds(v.size()),left(v.size());for(int k:pos){auto a=v[k];int occupied=0;for(int i=0;i<n;i++)occupied|=1<<((a.code>>(4*i))&15);for(int i=0;i<n;i++){int m=(a.code>>(4*i))&15;for(int t=2;t<=min(2*ds[i],T-1);t++)if(!(occupied&(1<<t))){int c=canon((a.code&~(15<<(4*i)))|(t<<(4*i)));int l=id[c];assert(l>=0);auto b=v[l];
// Independent seven-rank identity cross-check for all legal relocations at n<=3.
if(n<=3){auto w=windows(a.code);w.erase(w.begin()+3*i,w.begin()+3*i+3);int rank=matching_rank(w),delta=T-3-rank;assert(delta==(a.ck&(1<<i)?0:1));int d=ds[i];int masks[3]={mask(max(1,t-d),min(d,t-1)),mask(t,t),mask(t+1,min(T,t+d))};int excess=0;for(int B=1;B<8;B++){int U=0;for(int p=0;p<3;p++)if(B&(1<<p))U|=masks[p];int free_rank=__builtin_popcount((unsigned)U)-rank+matching_rank(w,U);excess=max(excess,__builtin_popcount((unsigned)B)-free_rank);}assert(b.D==delta+excess);}
if(b.D>1)continue;if(t<m)left[k]|=1<<i;bool K=a.ck&(1<<i),P=a.cp&(1<<i),H=a.ch&(1<<i);bool sh=(b.H!=a.H)&&!(b.H&~a.H),sp=(b.P!=a.P)&&!(b.P&~a.P);int bits=1|(abs(t-m)==1?2:0)|(K?4:0)|(P?8:0)|(H?16:0)|((K||sh)?32:0)|((K||sp)?64:0)|((K||sh||sp)?128:0);if(b.D==0)seeds[k]|=bits;else back[l].emplace_back(k,bits);}}}
// Prefix-normal-form regression: a free slot before a full label permits
// left rotation; at a prefix boundary even the exceptional missing-first
// label can move left. Check the necessary conditions without assuming D=0 exists.
for(int k:pos){auto a=v[k];int l=__builtin_ctz((unsigned)a.P)+1,b=32-__builtin_clz((unsigned)a.P);if(l>1){nonprefix++;assert(left[k]&a.cp);}
if(l==1){for(int i=0;i<n;i++)if(((a.code>>(4*i))&15)>b){lateLabels++;assert(left[k]&(1<<i));}}
if(!(left[k]&a.cp)){leftPstable++;assert(l==1);int r=0,s=0;for(int i=0;i<n;i++){int m=(a.code>>(4*i))&15;if(m<=b){r++;s+=m+ds[i]<=b;}else {assert(!(a.cp&(1<<i)));assert(m>=b+2&&ds[i]>b);}}assert(2*r+s==b+1);}
auto w=windows(a.code);
for(int i=0;i<n;i++)if(!(mask(w[3*i+2].first,w[3*i+2].second)&~a.K)&&((a.code>>(4*i))&15)>2)assert(left[k]&(1<<i));
if(!left[k]){leftAllstable++;assert(l==1&&a.H==a.P);
for(int i=0;i<n;i++){int m=(a.code>>(4*i))&15;bool f=!(mask(w[3*i].first,w[3*i].second)&~a.K),third=!(mask(w[3*i+2].first,w[3*i+2].second)&~a.K);if(third){stableThird++;assert(m==2);}if(f&&m<=ds[i]){stableEarlyFirst++;if(m+ds[i]>=b){earlyFirstDirect++;assert(seeds[k]&1);}}}
int ka=__builtin_ctz((unsigned)a.K)+1,kb=32-__builtin_clz((unsigned)a.K);if(ka<=2&&kb==b){coreEndsPrefixDirect++;assert(seeds[k]&1);}int s=0;for(int i=0;i<n;i++){int m=(a.code>>(4*i))&15;assert(m<=b);s+=m+ds[i]<=b;}assert(2*n+s==b+1);}}
for(int j=0;j<(int)names.size();j++){int bit=1<<j;auto &s=stat[j];s.states+=pos.size();vector<int> dist(v.size());queue<int>q;for(int k:pos)if(seeds[k]&bit){dist[k]=1;q.push(k);}while(!q.empty()){int k=q.front();q.pop();for(auto [l,bits]:back[k])if((bits&bit)&&!dist[l]){dist[l]=dist[k]+1;q.push(l);}}for(int k:pos){if(!dist[k]){s.miss++;if(!s.shown){s.shown=true;cout<<"first miss "<<names[j]<<" d=";for(int d:ds)cout<<d<<",";cout<<" m=";printtuple(v[k].code);cout<<"\n";}}s.longest=max(s.longest,dist[k]);}}
}
void prof(int i,int lo,long long den,long long num){if(i==n){if(ds.back()==cap?num<den:num<=den){
if(minimal_only){for(int j=0;j<n;j++)if(ds[j]>1){int d=ds[j];long long nn=num+(d==cap?0:-den/d)+den/(d-1);int capped=count(ds.begin(),ds.end(),cap)-(d==cap);if(capped?nn<den:nn<=den)return;}}run();}return;}for(int d=lo;d<=cap;d++){long long next=num+(d==cap?0:den/d);if(next>den)continue;ds.push_back(d);prof(i+1,d,den,next);ds.pop_back();}}
int main(int argc,char**argv){int maxn=argc>1?atoi(argv[1]):4;if(maxn<2||maxn>5){cerr<<"supported n: 2..5 (4-bit anchors)\n";return 2;}minimal_only=argc>2&&string(argv[2])=="minimal";for(n=minimal_only?maxn:2;n<=maxn;n++){T=3*n;cap=T-2;long long den=1;for(int d=1;d<=cap;d++)den=lcm(den,(long long)d);profiles=states=ones=singletons=nonprefix=leftPstable=leftAllstable=lateLabels=stableThird=stableEarlyFirst=earlyFirstDirect=coreEndsPrefixDirect=0;stat.assign(names.size(),{});prof(0,1,den,0);cout<<"n="<<n<<" profiles="<<profiles<<" states="<<states<<" D1="<<ones<<" singleton P="<<singletons<<"\n";cout<<"prefix normal form: nonprefix="<<nonprefix<<" late labels in prefix states="<<lateLabels<<" P-left-stable="<<leftPstable<<" all-left-stable="<<leftAllstable<<"\n";cout<<"core rotation checks: stable third-core labels="<<stableThird<<" stable early first-core labels="<<stableEarlyFirst<<" early first direct certificates="<<earlyFirstDirect<<" core ends prefix direct states="<<coreEndsPrefixDirect<<"\n";for(int j=0;j<(int)names.size();j++)cout<<names[j]<<": misses="<<stat[j].miss<<" maxdist="<<stat[j].longest<<"\n";cout<<flush;}}
