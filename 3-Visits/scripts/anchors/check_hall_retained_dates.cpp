#define main transport_main
#include "check_hall_vacancy_transport.cpp"
#undef main
#include <limits>
// Exact tiny matching independent of the transport graph.
int rank_jobs(const vector<U>& jobs,U free,int i=0){
 if(i==(int)jobs.size())return 0;
 int ans=rank_jobs(jobs,free,i+1);
 for(U a=jobs[i]&free;a;a&=a-1)ans=max(ans,1+rank_jobs(jobs,free^(a&-a),i+1));
 return ans;
}
U interval(int lo,int hi){lo=max(lo,1);hi=min(hi,T);if(lo>hi)return 0;return ((1u<<hi)-1)^((1u<<(lo-1))-1);}
U physical(U pair,int d){int x=day(pair),y=day(pair&(pair-1));
 if(x<=d&&y-x<=d)return interval(1,y+d);
 if(x<=d)return interval(y-d,x+d);
 if(y-x<=d)return interval(x-d,d);
 return 0;
}
struct Core{U K,J,I;};
Core get_core(const vector<U>& jobs,const array<U,5>& pairs,U free){
 U K=free;bool positive=false;
 for(U s=free;;s=(s-1)&free){int g=-pop(s);for(U j:jobs)g+=(j&~s)==0;
  assert(g<=1);if(g==1){positive=true;K&=s;}if(!s)break;
 }
 assert(positive);U J=0,I=0;
 for(int i=0;i<n;i++)if((jobs[i]&~K)==0){J|=1u<<i;I|=physical(pairs[i],ds[i]);}
 assert(pop(J)==pop(K)+1&&I&&K==(I&free));
 assert(I==interval(day(I),32-__builtin_clz(I)));
 return {K,J,I};
}
long long chart_tests,switch_tests,frontier_tests,switch_finish;
void test_chart(const array<U,5>&r,array<U,5>&p,int k,int at){
 if(at<n){if(at==k){p[at]=r[at];test_chart(r,p,k,at+1);}else for(U a=r[at];a;a&=a-1){p[at]=r[at]^(a&-a);test_chart(r,p,k,at+1);}return;}
 U free=E;for(int i=0;i<n;i++)free^=p[i];vector<U>jobs;for(int i=0;i<n;i++){U m=physical(p[i],ds[i]);assert((m&~p[i])==tab.ext[ds[i]][p[i]]);jobs.push_back(m&free);}
 int rank=rank_jobs(jobs,free);assert(rank>=n-1);if(rank==n)return;chart_tests++;
 auto core=get_core(jobs,p,free);
 for(int i=0;i<n;i++)if(!(core.J&(1u<<i))){U t=r[i]^p[i];assert(pop(t)==1&&!(t&core.K));
  for(U a=p[i];a;a&=a-1){U u=a&-a;U f2=(free^t)|u;auto p2=p;p2[i]=(p[i]^u)|t;vector<U>j2,bg;
   for(int j=0;j<n;j++){U v=physical(p2[j],ds[j])&f2;j2.push_back(v);if(j!=i)bg.push_back(v);}
   int b=rank_jobs(bg,f2),m=rank_jobs(j2,f2);bool in=(u&core.I)!=0;
   assert((b==n-1)==in);assert(m>=n-1);switch_tests++;frontier_tests+=in;
   if(m==n){assert(in);switch_finish++;}else {auto c2=get_core(j2,p2,f2);assert(((c2.J&(1u<<i))!=0)==in);}
  }
 }
}

// Each full label may move at most one visit; the deficient label retains both.
// DFS in the date exchange graph, never using a full label twice.
bool rainbow(const array<U,5>& r,const array<int,16>& owner,U hole,int k,U need,U seen){
 if(need&hole)return true;
 for(U a=need;a;a&=a-1){U b=a&-a;int j=owner[day(b)];if(j<0||j==k||(seen&(1u<<j)))continue;
  if(rainbow(r,owner,hole,k,tab.ext[ds[j]][r[j]^b],seen|(1u<<j)))return true;
 }
 return false;
}
bool ordinary(const array<U,5>&r,const array<int,16>&owner,U hole,int k,U need){
 U reached=0;
 while(need&~reached){U next=need&~reached;reached|=next;if(next&hole)return true;
 for(U a=next;a;a&=a-1){U b=a&-a;int j=owner[day(b)];if(j>=0&&j!=k)need|=tab.ext[ds[j]][r[j]^b];}}
 return false;
}
// Independent brute completion: maximum of 'broken' retained pairs. A broken
// pair means target intersects source in fewer than two dates. Equal-deadline
// labels are distinguished in the candidate, not sorted independently.
bool complete(const array<U,5>&r,int i,U free,int budget,bool keep_def,int k){
 if(i==n)return true;
 for(U t:tab.triples[ds[i]])if((t&free)==t){int loss=pop(t&r[i])<2;if(i==k&&keep_def&&loss)continue;if(loss<=budget&&complete(r,i+1,free^t,budget-loss,keep_def,k))return true;}
 return false;
}
long long cnt,srcs,uncolored,rain,one,two,one_keep,one_seed,two_seed,nonrain_seed,graph_diff,one_keep_seed;bool show_nr,show_one,show_two,show_graph,show_one_keep;
void probe(){profiles++;states.clear();idx.clear();seeds.clear();gen(0,E,-1);words+=states.size();for(int id=0;id<(int)states.size();id++){cnt++;auto s=states[id];auto r=decode(s.c);int k=0;while(pop(r[k])!=2)k++;bool seed=tightening_seed(id);srcs+=seed;
 array<int,16> own;own.fill(-1);for(int i=0;i<n;i++)for(U a=r[i];a;a&=a-1)own[day(a&-a)]=i;
 U need=tab.ext[ds[k]][r[k]];bool graph=ordinary(r,own,s.hole,k,need),path=rainbow(r,own,s.hole,k,need,1u<<k);assert(!path||graph);
 uncolored+=graph;rain+=path;
 if(!path){nonrain_seed+=seed;
   if(seed&&!show_nr){show_nr=true;cout<<"first no rainbow tightening ";print(id);cout<<"\n";}
   if(graph){graph_diff++;if(!show_graph){show_graph=true;cout<<"uncolored but no rainbow ";print(id);cout<<"\n";}}
   bool b1=complete(r,0,E,1,false,k),b2=b1||complete(r,0,E,2,false,k),bk=complete(r,0,E,1,true,k);
   one+=b1;two+=b2;one_keep+=bk;one_seed+=b1&&seed;two_seed+=b2&&seed;one_keep_seed+=bk&&seed;
   if(!b1&&seed&&!show_one){show_one=true;cout<<"first need >=2 breaks tightening ";print(id);cout<<"\n";}
   if(!b2&&seed&&!show_two){show_two=true;cout<<"first need >=3 breaks tightening ";print(id);cout<<"\n";}
   if(!bk&&seed&&!show_one_keep){show_one_keep=true;cout<<"first keep-def and 1 break fails tightening ";print(id);cout<<"\n";}
 }
 if(n<=2||id%503==0){assert(path==complete(r,0,E,0,true,k));array<U,5> p{};test_chart(r,p,k,0);}
}}
void pprof(int i,int lo,long long den,long long num){if(i==n){bool valid=ds.back()==cap?num<den:num<=den;if(!valid)return;if(minimal_only){for(int j=0;j<n;j++)if(ds[j]>2){int d=ds[j];long long nn=num-(d==cap?0:den/d)+den/(d-1);int k=count(ds.begin(),ds.end(),cap)-(d==cap);if(k?nn<den:nn<=den)return;}}probe();return;}for(int d=lo;d<=cap;d++){long long next=num+(d==cap?0:den/d);if(next>den)continue;ds.push_back(d);pprof(i+1,d,den,next);ds.pop_back();}}
int main(int argc,char**argv){int maxn=argc>1?atoi(argv[1]):3;minimal_only=argc>2&&string(argv[2])=="minimal";assert(maxn<=4);for(n=minimal_only?maxn:2;n<=maxn;n++){T=3*n;E=(1u<<T)-1;cap=T-2;init();long long den=1;for(int d=1;d<=cap;d++)den=lcm(den,(long long)d);profiles=words=cnt=srcs=uncolored=rain=one=two=one_keep=one_seed=two_seed=nonrain_seed=graph_diff=one_keep_seed=0;chart_tests=switch_tests=frontier_tests=switch_finish=0;show_nr=show_one=show_two=show_graph=show_one_keep=false;pprof(0,2,den,0);cout<<"n="<<n<<" profiles="<<profiles<<" states="<<cnt<<" seeds="<<srcs<<" ordinary="<<uncolored<<" rainbow="<<rain<<" uncolored_only="<<graph_diff<<" one_break_total="<<rain+one<<" two_break_total="<<rain+two<<" keep_def_one="<<rain+one_keep<<" seeds_no_rainbow="<<nonrain_seed<<" seeds_one_break="<<srcs-nonrain_seed+one_seed<<" seeds_two_break="<<srcs-nonrain_seed+two_seed<<" seeds_keep_def_one="<<srcs-nonrain_seed+one_keep_seed<<"\n"<<"chart tests="<<chart_tests<<" switch tests="<<switch_tests<<" frontier="<<frontier_tests<<" finish="<<switch_finish<<"\n"<<flush;}}
