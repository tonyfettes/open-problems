#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
#include <random>
using namespace std;
using I=boost::multiprecision::int256_t;using U=uint64_t;using A=array<int,64>;
int n; I Q,C,r[129]; long long nodes,words,cuts,empties,proper,unknown,limit=2000000;
vector<A> profiles;
I gcd128(I a,I b){return b?gcd128(b,a%b):a;}
bool dominates(const A& a,const A& b,int k){for(int j=0;j<k;j++)if(a[j]<b[j])return false;return true;}
void save(A w){sort(w.begin(),w.begin()+n);for(auto &p:profiles)if(dominates(w,p,n))return;profiles.erase(remove_if(profiles.begin(),profiles.end(),[&](auto &p){return dominates(p,w,n);}),profiles.end());profiles.push_back(w);}
int solve(const A& d,int k,long long budget,bool keep){
 if(k>31)return -1;
 U full=(U(1)<<k)-1; unordered_set<U> no;A w{};
 auto dfs=[&](auto&&self,U l,U r,int j)->int{
  if(j==k)return 1;if(--budget<0)return -1;
  U key=(min(l,r)<<k)|max(l,r);if(no.count(key))return 0;
  U a=l,b=r;int req=0,cap=0;
  for(int t=j;t<k;t++){req+=__builtin_ctzll(a)+__builtin_ctzll(b)+2;cap+=d[t];a&=a-1;b&=b-1;if(req>cap){no.insert(key);return 0;}}
  for(int s=min(2*k,d[j]);s>=2;s--)for(U x=l;x;x&=x-1){int i=__builtin_ctzll(x)+1,h=s-i;if(h<1||h>k||!(r&(U(1)<<(h-1)))||(l==r&&i>h))continue;w[j]=s;int z=self(self,l^(U(1)<<(i-1)),r^(U(1)<<(h-1)),j+1);if(z!=0)return z;}
  no.insert(key);return 0;
 };
 int ret=dfs(dfs,full,full,0);if(ret==1&&keep){for(int j=0;j<k;j++)assert(w[j]<=d[j]);save(w);}return ret;
}
bool greedy(const A& d){
 U full=(U(1)<<n)-1;static mt19937 rng(20261211);
 for(int mode=0;mode<10;mode++){
  U l=full,r=full; A w{};bool good=true;
  for(int j=0;j<n;j++){
   int best=-1000000000,bi=-1,bh=-1;
   for(U a=l;a;a&=a-1){int i=__builtin_ctzll(a)+1;int b=d[j]-i;if(b<=0)continue;
    U cand=r&((U(1)<<min(b,n))-1);if(!cand)continue;
    int h=64-__builtin_clzll(cand);
    int key=1000*(i+h)+(mode==0?-abs(i-h):mode==1?abs(i-h):mode==2?i:mode==3?-i:(int)(rng()%1000));
    if(key>best){best=key;bi=i;bh=h;}
   }
   if(bi<0){good=false;break;}
   w[j]=bi+bh;l^=U(1)<<(bi-1);r^=U(1)<<(bh-1);
  }
  if(good){assert(!l&&!r);for(int j=0;j<n;j++)assert(w[j]<=d[j]);save(w);return true;}
 }
 return false;
}
bool cycles(const A& d){
 vector<int> neg,pos;for(int i=0;i<n;i++){int x=d[i]-n-1;if(x<0)neg.push_back(-x);if(x>0)pos.push_back(x);}
 for(int mode=0;mode<11;mode++){
  auto ns=neg,ps=pos;if(mode==1)reverse(ns.begin(),ns.end());
  vector<U> shapes;A w{};int k=0;bool ok=true;
  if(mode<3){
   for(int loss:ns){int left=loss,at=0;U shape=1;w[k++]=n+1-loss;
    while(left>0){if(ps.empty()){ok=false;break;}
     auto it=(mode==2)?prev(ps.end()):lower_bound(ps.begin(),ps.end(),left);if(it==ps.end())--it;
     int v=min(*it,left);ps.erase(it);left-=v;at+=v;w[k++]=n+1+v;shape|=U(1)<<at;
    }
    if(!ok)break;shapes.push_back(shape);
   }
  }else{
   if(mode>=7){
    sort(ns.begin(),ns.end());
    while(!ns.empty()&&!ps.empty()&&ns.back()>ps.back()){
     int loss=ns.back(),left=loss,at=0;ns.pop_back();U shape=1;w[k++]=n+1-loss;
     while(left>0){if(ps.empty()){ok=false;break;}auto it=(mode&1)?lower_bound(ps.begin(),ps.end(),left):prev(ps.end());if(it==ps.end())--it;int v=min(*it,left);ps.erase(it);left-=v;at+=v;w[k++]=n+1+v;shape|=U(1)<<at;}
     if(!ok)break;shapes.push_back(shape);
    }
    if(!ok)continue;
   }
   sort(ns.begin(),ns.end());if(mode&1)reverse(ps.begin(),ps.end());
   for(int cap:ps){if(ns.empty())break;int at=0;U shape=1;
    while(!ns.empty()){
     auto it=upper_bound(ns.begin(),ns.end(),cap-at);if(it==ns.begin())break;
     if(mode==5||mode==6||mode>=9)it=ns.begin();else --it;
     int v=*it;ns.erase(it);at+=v;w[k++]=n+1-v;shape|=U(1)<<at;
    }
    if(at){w[k++]=n+1+at;shapes.push_back(shape);}
   }
   ok=ns.empty();
  }
  if(!ok)continue;while(k<n)w[k++]=n+1;
  sort(shapes.rbegin(),shapes.rend());int budget=3000;
  auto pack=[&](auto&&self,U used,int j)->bool{if(j==(int)shapes.size())return true;if(--budget<0)return false;U sh=shapes[j];for(int i=0;i+64-__builtin_clzll(sh)<=n;i++)if(!(used&(sh<<i))&&self(self,used|(sh<<i),j+1))return true;return false;};
  if(pack(pack,0,0)){sort(w.begin(),w.begin()+n);assert(dominates(d,w,n));save(w);return true;}
 }
 return false;
}
bool suffix(const A& l,const A& u,I spare,int i){int shift=2*i;if(l[i]<=shift)return false;I total=0;for(int j=i;j<n;j++){int a=l[j],b=u[j];I cap=r[a]-r[b];if(spare>=cap){total+=r[a-shift];spare-=cap;}else{I num=spare*a*b,den=(a-shift)*(b-shift);total+=r[b-shift]+(num+den-1)/den;spare=0;}}return total*6<Q*5 || (l[i]-shift>=4 && total*20<Q*17);}
void box(A l,A u){
 if(nodes>=limit){unknown++;return;}nodes++;
 I pref[65]{};int s=0;
 for(int j=0;j<n;j++){if(l[j]>u[j]){empties++;return;}pref[j+1]=pref[j]+r[u[j]];s+=u[j];if(j<n-1&&s<(j+1)*(j+2)){proper++;return;}}
 if(pref[n]>=C){empties++;return;}I spare=C-pref[n];
 for(int j=0;j<n;j++){int a=max(l[j],j?l[j-1]:2),b=u[j];if(a>b){empties++;return;}while(a<b){int mid=(a+b)/2,k=upper_bound(u.begin(),u.begin()+j+1,mid)-u.begin();I need=(j+1-k)*r[mid]-(pref[j+1]-pref[k]);if(need>=spare)a=mid+1;else b=mid;}l[j]=a;}
 for(int i=1;i<n;i++)if(suffix(l,u,spare,i)){cuts++;return;}
 int loss=0,gain=0,shorts=0,longs=0;
 for(int i=0;i<n;i++){int x=l[i]-n-1;if(x<0){loss-=x;shorts++;}if(x>0){gain+=x;longs++;}}
 if(gain>=loss&&(l[0]>=n||loss+min(shorts,longs)<=n)){words++;return;}
 for(auto &p:profiles)if(dominates(l,p,n)){words++;return;}
 int j=-1;I best=0;for(int i=0;i<n;i++)if(r[l[i]]-r[u[i]]>best){best=r[l[i]]-r[u[i]];j=i;}
 if(j==-1){if(cycles(l)||greedy(l)){words++;return;}int ans=solve(l,n,5000000,true);if(ans==1){words++;return;}if(ans==0&&solve(l,n-1,5000000,false)==0){proper++;return;}unknown++;if(unknown<=5){cerr<<"unclosed "<<n<<" "<<ans<<":";for(int i=0;i<n;i++)cerr<<" "<<l[i];cerr<<"\n";}return;}
 if(cycles(l)||greedy(l)||solve(l,n,100,true)==1){words++;return;}
 int mid=2*l[j]*u[j]/(l[j]+u[j]);assert(mid>=l[j]&&mid<u[j]);A u0=u,l1=l;for(int i=0;i<=j;i++)u0[i]=min(u0[i],mid);for(int i=j;i<n;i++)l1[i]=max(l1[i],mid+1);box(l,u0);box(l1,u);
}
int main(int argc,char**argv){bool complete=true;int lo=argc>1?atoi(argv[1]):6,hi=argc>2?atoi(argv[2]):lo;if(argc>3)limit=atoll(argv[3]);for(n=lo;n<=hi;n++){assert(n<=60);Q=42;for(int j=1;j<=2*n;j++)Q=Q/gcd128(Q,j)*j;C=Q/42*37;for(int j=1;j<=2*n;j++)r[j]=Q/j;nodes=words=cuts=empties=proper=unknown=0;profiles.clear();A l{},u{};for(int j=0;j<n;j++){l[j]=2;u[j]=n+j;}box(l,u);cout<<"m="<<n<<" boxes="<<nodes<<" density="<<empties<<" cuts="<<cuts<<" words="<<words<<" proper="<<proper<<" unknown="<<unknown<<" cache="<<profiles.size()<<endl;complete &= unknown==0;}return complete?0:1;}
