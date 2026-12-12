const Cn=53n,Cd=60n;
let total=0,covered=0;
const misses=new Map();
for(let a=5n;a<=150n;a++)for(let t=1n;Cd*t<=Cn*a;t++){
 total++;
 const r=Cn*a-Cd*t;
 const slope=Cn*(a-t)-r;
 if(slope!==7n*t)throw Error("slope");
 let pass=true;
 for(let d=a+1n;d<=2n*a;d++){
  const f=d*(a-t)/a;
  if(d*r>Cn*a*f){pass=false;break;}
 }
 if(pass)covered++;else misses.set(Number(t),(misses.get(Number(t))??0)+1);
 if(t>=8n&&!pass)throw Error("uncovered high multiplicity");
}
if(total!==9923||covered!==9040)throw Error("grid size");
for(let a=8n;a<=150n;a++){
 for(let d=a+1n;d<=2n*a;d++){
  const h=d*(53n*a-420n)>53n*a*(d*(a-7n)/a);
  if(h!==(a>=106n&&d===a+1n))throw Error("seven-label exceptional d");
 }
 if(a>=106n&&(56n*(a+1n)-60n<=53n*(a+1n)))throw Error("eight-label coefficient");
}
function passesFrom(a,m,q,b,D){
 if(D<=0n||a<=m)return false;
 if(53n*b*(a-m)<60n*a*q)return false;
 for(let d=D;d<D+a;d++)if(60n*q*d>53n*b*(d*(a-m)/a))return false;
 return true;
}
let sixNear=0;
for(let a=7n;a<=150n;a++)for(const offset of [1n,2n]){
 const b=a+offset;
 if(passesFrom(a,6n,53n*a-360n,60n*a,b)){sixNear+=2;continue;}
 for(const k of [1n,2n]){
  const rem=53n*a*b-360n*b-60n*k*a, den=60n*a*b;
  if(rem<=0n){sixNear++;continue;}
  const min=b+(k===1n?1n:0n);
  const minFromDensity=den/rem+1n;
  const D=min>minFromDensity?min:minFromDensity;
  if(!passesFrom(a,6n+k,rem,den,D))throw Error("six-label near deadline "+[a,offset,k]);
  sixNear++;
 }
}
const q=265n**53n, den=2n**53n;
let a=0n,b=10n**21n;
while(b-a>1n){
 const mid=(a+b)/2n;
 if(mid**6n*den<q)a=mid;else b=mid;
}
if(!(a**6n*den<q&&b**6n*den>=q))throw Error("integer span");
console.log(JSON.stringify({total,covered,misses:Object.fromEntries(misses),sixNear,maxTasks:""+a,maxDeadline:""+(10n*a-10n)}));
