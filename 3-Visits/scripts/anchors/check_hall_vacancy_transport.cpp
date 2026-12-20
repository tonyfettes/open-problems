// c++ -O3 -std=c++17 check_transport.cpp -o check_transport
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <queue>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t; using Code=uint64_t;
int n,T,cap; U E; vector<int> ds; bool minimal_only=false; 
int pop(U m){return __builtin_popcount(m);} int day(U m){return __builtin_ctz(m)+1;}
int req(U m){int p=0,d=0;while(m){int t=day(m);d=max(d,t-p);p=t;m&=m-1;}return d;}
struct Tables {vector<vector<U>> ext; vector<vector<U>> triples,pairs; vector<Code> code;} tab;
void init(){tab.ext.assign(cap+1,vector<U>(1<<T));tab.triples.assign(cap+1,{});tab.pairs.assign(cap+1,{});tab.code.assign(1<<T,0);for(U m=1;m<=E;m++){U bit=m&-m;tab.code[m]=tab.code[m^bit]|(Code(1)<<(3*(day(bit)-1)));if(pop(m)!=3)continue;int b=req(m);for(int d=max(2,b);d<=cap;d++){tab.triples[d].push_back(m);for(U t=m;t;t&=t-1){U bit=t&-t;tab.ext[d][m^bit]|=bit;}}}for(int d=2;d<=cap;d++)for(U m=1;m<=E;m++)if(pop(m)==2&&tab.ext[d][m])tab.pairs[d].push_back(m);}
Code encode(array<U,5> r){for(int i=0,j;i<n;i=j){for(j=i+1;j<n&&ds[j]==ds[i];j++);sort(r.begin()+i,r.begin()+j);}Code c=0;for(int i=0;i<n;i++)c|=tab.code[r[i]]*(i+1);return c;}
struct State{Code c;U hole;uint8_t defect;};
vector<State> states;unordered_map<Code,int> idx;vector<int> seeds;array<U,5> rows;
void gen(int i,U rem,int k){if(i==n){if(k<0)return;assert(pop(rem)==1);Code c=encode(rows);int id=states.size();assert(idx.emplace(c,id).second);states.push_back({c,rem,(uint8_t)k});if(tab.ext[ds[k]][rows[k]]&rem)seeds.push_back(id);return;}
for(int kind=0;kind<2;kind++){if(kind&&k>=0)continue;auto &list=kind?tab.pairs[ds[i]]:tab.triples[ds[i]];for(U m:list){if((m&rem)!=m)continue;if(i&&ds[i]==ds[i-1]&&m<rows[i-1])continue;rows[i]=m;gen(i+1,rem^m,kind?i:k);}}}
array<U,5> decode(Code c){array<U,5> r{};for(int t=0;t<T;t++){int l=(c>>(3*t))&7;if(l)r[l-1]|=1u<<t;}return r;}
// reverse moves: transfer (same hole), and a full label moves a date to hole.
// All edges reversible. The monotone filters are applied in reverse BFS.
template<class F>void neighbors(int id,F visit,bool swaps=false){auto s=states[id];auto r=decode(s.c);int k=0;while(pop(r[k])!=2)k++;U q=s.hole,avail=tab.ext[ds[k]][r[k]];for(U a=avail&~q;a;a&=a-1){U b=a&-a;int j=((s.c>>(3*(day(b)-1)))&7)-1;assert(j>=0&&j!=k);auto u=r;u[k]|=b;u[j]^=b;auto it=idx.find(encode(u));assert(it!=idx.end());visit(it->second,0);}
for(int j=0;j<n;j++)if(j!=k)for(U a=r[j];a;a&=a-1){U b=a&-a;U pair=r[j]^b;if(!(tab.ext[ds[j]][pair]&q))continue;auto u=r;u[j]=pair|q;auto it=idx.find(encode(u));assert(it!=idx.end());visit(it->second,b<q?-1:1);}
if(swaps)for(int i=0;i<n;i++)if(i!=k)for(int j=i+1;j<n;j++)if(j!=k)for(U a=r[i];a;a&=a-1)for(U b=r[j];b;b&=b-1){U x=a&-a,y=b&-b;auto u=r;u[i]=(r[i]^x)|y;u[j]=(r[j]^y)|x;if(!(tab.ext[ds[i]][r[i]^x]&y)||!(tab.ext[ds[j]][r[j]^y]&x))continue;auto it=idx.find(encode(u));assert(it!=idx.end());visit(it->second,0);}}
void print(int id){auto r=decode(states[id].c);cout<<"d=";for(int d:ds)cout<<d<<",";cout<<" rows=";for(int i=0;i<n;i++){cout<<"(";for(U a=r[i];a;a&=a-1)cout<<day(a)<<",";cout<<")";}cout<<" hole="<<day(states[id].hole);}
// Exact partial initializations from a shortest-deadline tightening (only steps that actually violate the tightened deadline).
// Usual case: x,y remain, z is hole. Exceptional case x=a+1,y=2a+2:
// move some other visit t in [2,a] to a+1, keeping (t,y).
bool tightening_seed(int id){auto r=decode(states[id].c);int k=0;while(pop(r[k])!=2)k++;int a=ds[0];if(ds[k]!=a||a>=n)return false;int x=day(r[k]),y=day(r[k]&(r[k]-1)),z=day(states[id].hole);if(z<=y)return false;int relaxed=req(r[k]|states[id].hole);if(relaxed==a+1)return true; if(relaxed<=a)return false;if(y!=2*a+2||x<2||x>a||z>y+a+1)return false;int i=((states[id].c>>(3*a))&7)-1;assert(i>=0&&i!=k);U old=(r[i]^(1u<<a))|(1u<<(x-1));
if(req(old)>ds[i]||(ds[i]==a&&day(old)==x))return false;
for(int t=x+1;t<=a;t++){int j=((states[id].c>>(3*(t-1)))&7)-1;if(j<0||ds[j]!=a||day(r[j])!=t)return false;}return true;}
long long profiles,words,miss[5],seedmiss[5],seedcount;int maxdist[5],seedmax[5];bool shown[5],seedshown[5];
void run(){profiles++;states.clear();idx.clear();seeds.clear();gen(0,E,-1);words+=states.size();seedcount+=count_if(states.begin(),states.end(),[&](const State& s){return tightening_seed(&s-states.data());});for(int mode=0;mode<5;mode++){vector<int> dist(states.size());queue<int> q;for(int i:seeds){dist[i]=1;q.push(i);}while(!q.empty()){int i=q.front();q.pop();neighbors(i,[&](int j,int direction){if(mode==1&&direction!=0)return;if(mode==2&&direction<0)return;if(mode==3&&direction>0)return;if(!dist[j]){dist[j]=dist[i]+1;q.push(j);}},mode==4);}for(int i=0;i<(int)states.size();i++){if(tightening_seed(i)){seedmiss[mode]+=!dist[i];if(!dist[i]&&!seedshown[mode]){seedshown[mode]=true;cout<<"first tightening miss mode="<<mode<<" ";print(i);cout<<"\n"<<flush;}seedmax[mode]=max(seedmax[mode],dist[i]);}if(!dist[i]){miss[mode]++;if(!shown[mode]){shown[mode]=true;cout<<"first miss mode="<<mode<<" ";print(i);cout<<"\n"<<flush;}}maxdist[mode]=max(maxdist[mode],dist[i]);}}}
void prof(int i,int lo,long long den,long long num){if(i==n){bool valid=ds.back()==cap?num<den:num<=den;if(!valid)return;if(minimal_only){for(int j=0;j<n;j++)if(ds[j]>2){int d=ds[j];long long nn=num-(d==cap?0:den/d)+den/(d-1);int k=count(ds.begin(),ds.end(),cap)-(d==cap);if(k?nn<den:nn<=den)return;}}run();return;}for(int d=lo;d<=cap;d++){long long next=num+(d==cap?0:den/d);if(next>den)continue;ds.push_back(d);prof(i+1,d,den,next);ds.pop_back();}}
int main(int argc,char**argv){int maxn=argc>1?atoi(argv[1]):3;minimal_only=argc>2&&string(argv[2])=="minimal";assert(maxn<=4);for(n=minimal_only?maxn:2;n<=maxn;n++){T=3*n;E=(1u<<T)-1;cap=T-2;init();long long den=1;for(int d=1;d<=cap;d++)den=lcm(den,(long long)d);profiles=words=seedcount=0;fill(miss,miss+5,0);fill(seedmiss,seedmiss+5,0);fill(maxdist,maxdist+5,0);fill(seedmax,seedmax+5,0);fill(shown,shown+5,false);fill(seedshown,seedshown+5,false);prof(0,2,den,0);cout<<"n="<<n<<" profiles="<<profiles<<" states="<<words<<"\n";cout<<"tightening seeds="<<seedcount<<"\n";for(int m=0;m<5;m++)cout<<"mode="<<m<<" misses="<<miss[m]<<" maxdist="<<maxdist[m]<<" seedmiss="<<seedmiss[m]<<" seedmax="<<seedmax[m]<<"\n";cout<<flush;}}
