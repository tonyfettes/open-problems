// Verify five-minimum exclusion for minima 62–66 using exact endpoint batches.
// Exact exhaustion of six minimum labels for a globally fewest-task 10-Visits
// obstruction with density strictly below 53/60. See the associated proof note.
// Jump between changes in the two integer deletions. In between, each
// later original day adds one free day and the density inequality improves.
function jump(d,p,A,B,F,end){
 const m=p-A,k=B-F,x=d*A/p;
 let next=end;
 if(m){const c=d-x,v=c*p/m+1n;if(v<next)next=v;}
 if(k){const c=x-x*F/B,v=d+c*B/k+1n-x;if(v<next)next=v;}
 if(next<=d)throw Error("nonadvancing window check");
 return next;
}
function lastFailure(start,safe,a,A,Ld,Rd){
 let D=start;
 const slope=Ld-Rd;
 if(slope<=0n)throw Error("nonpositive local slope");
 for(let d=start;d<safe;){
  const next=jump(d,a,A,1n,1n,safe),gap=Rd*d-Ld*(d*A/a);
  if(gap>0n){const goodAt=d+(gap+slope-1n)/slope;D=goodAt<next?goodAt:next;}
  d=next;
 }
 return D;
}
const groupedSkips=(()=>{
const C=53n,Q=60n,min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b,up=(a,b)=>(a+b-1n)/b;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
function mass(ds,counts){
 let L=C,den=Q;
 for(let i=0;i<ds.length;i++)if(counts[i]){
  if(ds[i]===0n)return [-1n,1n];
  L=L*ds[i]-counts[i]*den;den*=ds[i];
  let z=gcd(L<0n?-L:L,den);L/=z;den/=z;
 }
 return [L,den];
}
function covers(a,A,B,F,R,den,D,L,ld){
 if(A<=0n||F<=0n||L<=0n)return false;
 const gain=L*den*A*F-R*ld*a*B;
 if(gain<0n)return false;
 const P=a*(B/gcd(B,A)),err=F*(a-gcd(a,A))+a*(B-gcd(B,F));
 const firstSafe=gain>0n?up(L*den*err,gain):D+P;
 const end=min(D+P,max(D,firstSafe));
 for(let d=D;d<end;d=jump(d,a,A,B,F,end)){
  const f=(d*A/a)*F/B;
  if(!f||L*den*f<R*ld*d)return false;
 }
 return true;
}
function cutoff(a,ds,mult,R,den){
 const A=a-5n, vs=ds.map(d=>d*A/a), [L,ld]=mass(vs,mult);
 const gain=L*den*A-R*ld*a;
 if(gain<=0n||L<=0n)throw Error("no later deadline cutoff");
 const err=a-gcd(a,A),safe=up(L*den*err,gain),start=max(ds.at(-1)+1n,den/R+1n);
 return lastFailure(start,safe,a,A,L*den,R*ld);
}
function selects(mult,k,first=0){
 const rem=mult.slice();
 for(let i=first;i<rem.length&&k;i++){const u=min(k,rem[i]);rem[i]-=u;k-=u;}
 if(k)throw Error("more labels than selected");
 return rem;
}
function direct(a,ds,mult,R,den,D){
 const total=mult.reduce((x,y)=>x+y,0n);
 if(total<a&&covers(a,a-total,1n,1n,R,den,D,C,Q))return true;
 for(let m=5n;m<total&&m<a;m++){
  const A=a-m, vs=ds.map(d=>d*A/a), left=selects(mult,m), [L,ld]=mass(vs,left);
  if(covers(a,A,1n,1n,R,den,D,L,ld))return true;
 }
 return false;
}
function staged(a,ds,mult,R,den,D){
 const A=a-5n,xs=ds.map(d=>d*A/a),raw=selects(mult,5n);
 for(let pivot=1;pivot<xs.length;pivot++){
  const B=xs[pivot], available=raw.slice(pivot).reduce((x,y)=>x+y,0n);
  for(let k=1n;k<=available&&k<B;k++){
   const F=B-k, vs=xs.map(x=>x*F/B),left=selects(raw,k,pivot),[L,ld]=mass(vs,left);
   if(covers(a,A,B,F,R,den,D,L,ld))return true;
  }
 }
 return false;
}
function intervalCovered(a,ds,mult,d,lo,hi,R,den){
 const bDen=den*d,RMax=R*d-lo*den,RMin=R*d-hi*den;
 const D=max(d+1n,bDen/RMax+1n), data=[...ds,d], small=[...mult,lo];
 const total=small.reduce((u,v)=>u+v,0n);
 function attempt(m){
  if(m>=a)return false;
  const A=a-m, vs=data.map(x=>x*A/a), ls=selects(small,m);
  const [L1,ld1]=mass(vs,ls);
  if(!covers(a,A,1n,1n,RMax,bDen,D,L1,ld1))return false;
  ls[ls.length-1]+=hi-lo;
  const [L2,ld2]=mass(vs,ls);
  return covers(a,A,1n,1n,RMin,bDen,D,L2,ld2);
 }
 if(attempt(total))return true;
 for(let m=5n;m<total&&m<a;m++)if(attempt(m))return true;
 return false;
}

function groupedSkips(a,ds,mult,d,R,den,top){
 const intervals=[];
 function check(lo,hi){
  if(lo>=hi)return;
  if(intervalCovered(a,ds,mult,d,lo,hi,R,den)){intervals.push([lo,hi]);return;}
  const m=(lo+hi)/2n;check(lo,m);check(m+1n,hi);
 }
 check(1n,top);return intervals;
}
 return groupedSkips;})();
function twoDeadlines(lo,hi){const C=53n,Q=60n;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const max=(a,b)=>a>b?a:b, min=(a,b)=>a<b?a:b;
const up=(a,b)=>(a+b-1n)/b;
function direct(a,m,n,den,D){
 if(n<=0n)return true;
 if(m>=a||C*den*(a-m)<Q*a*n)return false;
 for(let d=D;d<D+a;d=jump(d,a,a-m,1n,1n,D+a))if(C*den*(d*(a-m)/a)<Q*n*d)return false;
 return true;
}
function inherited(a,b,t,u,k,R,den,D){
 const A=a-5n-u, B=b*A/a, free=B-k, left=t-u-k;
 if(A<=0n||free<=0n||left<0n)return false;
 const L=C*free-Q*left, ld=Q*free;
 if(L<=0n)return false;
 const gain=L*den*A*free-R*ld*a*B;
 if(gain<0n)return false;
 const P=a*(B/gcd(B,A));
 const err=free*(a-gcd(a,A)) + a*(B-gcd(B,free));
 const firstSafe=gain>0n?up(L*den*err,gain):D+P;
 const end=min(D+P,max(D,firstSafe));
 for(let d=D;d<end;d=jump(d,a,A,B,free,end)){
  const projected=(d*A/a)*free/B;
  if(projected<1n||L*den*projected<R*ld*d)return false;
 }
 return true;
}
const missed=[],rows=new Map(),counts={base:0,charged:0,double:0,mixed:0};
for(let a=BigInt(lo);a<=BigInt(hi);a++){
 const R=C*a-5n*Q,den=Q*a;
 for(let b=a+1n;b<=2n*a;b++){
  if(b*R<=den||direct(a,5n,R,den,b))continue;
  for(let t=1n;t*den<b*R;t++){
   let old=false;
   for(let k=1n;k<=t&&k+5n<a;k++){
    const n=R*b-k*den,dr=den*b;
    if(n<=0n||direct(a,5n+k,n,dr,max(b+(k===t?1n:0n),dr/n+1n))){old=true;break;}
   }
   if(old)continue;
   counts.base++;
   const tail=R*b-t*den, dr=den*b, D=max(b+1n,dr/tail+1n);
   let pass=false;
   for(let u=0n;u<=t&&u+5n<a;u++)if(inherited(a,b,t,u,0n,tail,dr,D)){
    pass=true;counts.charged++;break;
   }
   if(pass)continue;
   const B=(a-5n)*b/a;
   for(let k=1n;k<=t&&k<B;k++)if(inherited(a,b,t,0n,k,tail,dr,D)){
    pass=true;counts.double++;break;
   }
   if(pass)continue;
   for(let u=1n;u<=t&&u+5n<a&&!pass;u++){
    const C0=(a-5n-u)*b/a;
    for(let k=1n;k+u<=t&&k<C0;k++)if(inherited(a,b,t,u,k,tail,dr,D)){
     pass=true;counts.mixed++;break;
    }
   }
   if(pass)continue;
   missed.push([Number(a),Number(b),Number(t)]);
   rows.set(Number(a),(rows.get(Number(a))??0)+1);
  }
 }
}
const summary={...counts,remaining:missed.length,rows:rows.size,minA:missed[0]?.[0],minGap:missed.length?Math.min(...missed.map(([a,b])=>b-a)):null,maxGap:missed.length?Math.max(...missed.map(([a,b])=>b-a)):null,minMultiplicity:missed.length?Math.min(...missed.map(([, ,t])=>t)):null,maxMultiplicity:missed.length?Math.max(...missed.map(([, ,t])=>t)):null};
return {missed,summary};
}
function flexibleTwoDeadlines(data){
const C=53n,Q=60n;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;},min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
const up=(a,b)=>(a+b-1n)/b;
function plan(a,b,t,p,mA,mB,moreA,moreB,R,den,D){
 const m=mA+mB,A=p-m;
 if(A<=0n||(m===0n&&moreA+moreB===0n))return false;
 const z=a*A/p,y=b*A/p;
 const k=moreA+moreB,B=moreA?z:y;
 if(B<=k)return false;
 const free=B-k,d1=z*free/B,d2=y*free/B;
 const l1=5n-mA-moreA,l2=t-mB-moreB;
 if((l1&&d1===0n)||(l2&&d2===0n))return false;
 const v1=d1||1n,v2=d2||1n;
 const L=C*v1*v2-Q*l1*v2-Q*l2*v1,ld=Q*v1*v2;
 if(L<=0n)return false;
 const gain=L*den*A*free-R*ld*p*B;
 if(gain<0n)return false;
 const P=p*(B/gcd(B,A));
 const err=free*(p-gcd(p,A))+p*(B-gcd(B,free));
 const firstSafe=gain>0n?up(L*den*err,gain):D+P;
 const end=min(D+P,max(D,firstSafe));
 for(let d=D;d<end;d=jump(d,p,A,B,free,end)){
   const f=(d*A/p)*free/B;
   if(f<1n||L*den*f<R*ld*d)return false;
 }
 return true;
}
const missed=[],counts={same:0,forward:0,reverse:0};
outer:for(const [aa,bb,tt] of data){
 const a=BigInt(aa),b=BigInt(bb),t=BigInt(tt),den=Q*a*b,R=C*a*b-Q*5n*b-Q*t*a,D=max(b+1n,den/R+1n);
 for(let x=0n;x<=5n;x++)for(let u=0n;u<=t;u++){
   if(plan(a,b,t,a,x,u,0n,0n,R,den,D)){counts.same++;continue outer;}
 }
 for(let x=0n;x<=5n;x++)for(let u=0n;u<=t;u++){
   for(let k=1n;k<=t-u;k++)if(plan(a,b,t,a,x,u,0n,k,R,den,D)){counts.forward++;continue outer;}
 }
 for(let u=1n;u<=t;u++){
   if(plan(a,b,t,b,0n,u,0n,0n,R,den,D)){counts.reverse++;continue outer;}
   for(let k=1n;k<=5n;k++)if(plan(a,b,t,b,0n,u,k,0n,R,den,D)){counts.reverse++;continue outer;}
 }
 missed.push([aa,bb,tt]);
}
return {missed,counts};}

function threeDeadlines(data,extra){
const C=53n,Q=60n,min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b,up=(a,b)=>(a+b-1n)/b;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
function cutoff(a,b,t,R,den){
 const A=a-5n,B=b*A/a,L=C*B-Q*t,ld=Q*B;
 const gain=L*den*A-R*ld*a;
 if(gain<=0n||L<=0n)throw Error("no third deadline cutoff");
 const err=a-gcd(a,A),safe=up(L*den*err,gain);
 const start=max(b+1n,den/R+1n);
 return lastFailure(start,safe,a,A,L*den,R*ld);
}
function plan(a,b,c,t,s,mB,mC,kB,kC,R,den,D){
 const A=a-5n-mB-mC, B=b*A/a, Z=c*A/a, k=kB+kC;
 const P0=kB?B:Z, free=P0-k;
 if(A<=0n||B<=0n||Z<=0n||free<=0n)return false;
 const b0=B*free/P0,c0=Z*free/P0;
 const leftB=t-mB-kB,leftC=s-mC-kC;
 if(leftB<0n||leftC<0n||(leftB&&b0===0n)||(leftC&&c0===0n))return false;
 const vb=b0||1n,vc=c0||1n;
 const L=C*vb*vc-Q*(leftB*vc+leftC*vb),ld=Q*vb*vc;
 if(L<=0n)return false;
 const gain=L*den*A*free-R*ld*a*P0;
 if(gain<0n)return false;
 const period=a*(P0/gcd(P0,A));
 const err=free*(a-gcd(a,A))+a*(P0-gcd(P0,free));
 const firstSafe=gain>0n?up(L*den*err,gain):D+period;
 const end=min(D+period,max(D,firstSafe));
 for(let d=D;d<end;d=jump(d,a,A,P0,free,end)){
  const f=(d*A/a)*free/P0;
  if(f<1n||L*den*f<R*ld*d)return false;
 }
 return true;
}
const failed=[],counts={triples:data.length,zeroThird:0,cases:0,keep:0,common:0,staged:0,mixed:0};
for(const [aa,bb,tt] of data){
 const a=BigInt(aa),b=BigInt(bb),t=BigInt(tt);
 if(5n+t>a)throw Error("two-group head cannot round robin");
 const den0=Q*a*b,R0=C*a*b-Q*5n*b-Q*t*a;
 const upper=cutoff(a,b,t,R0,den0),start=max(b+1n,den0/R0+1n);
 if(start===upper)counts.zeroThird++;
 for(let c=start;c<upper;c++){
  const intervals=groupedSkips(a,[a,b],[5n,t],c,R0,den0,(R0*c-1n)/den0);
  let ix=0;
  byMultiplicity:for(let s=1n;s*den0<R0*c;s++){
   if(ix<intervals.length&&intervals[ix][0]===s){
    const hi=intervals[ix++][1];counts.cases+=Number(hi-s+1n);s=hi;continue;
   }
  counts.cases++;
  const R=R0*c-s*den0,den=den0*c,D=max(c+1n,den/R+1n);
  if(plan(a,b,c,t,s,0n,0n,0n,0n,R,den,D)){counts.keep++;continue;}
  for(let u=0n;u<=t&&u+5n<a;u++)for(let v=0n;v<=s&&u+v+5n<a;v++){
   if(u+v&&plan(a,b,c,t,s,u,v,0n,0n,R,den,D)){counts.common++;continue byMultiplicity;}
  }
  for(let x=0n;x<=t;x++)for(let y=0n;y<=s;y++){
   if(x+y&&plan(a,b,c,t,s,0n,0n,x,y,R,den,D)){counts.staged++;continue byMultiplicity;}
  }
  if(extra){
   for(let u=0n;u<=t&&u+5n<a;u++)for(let v=0n;v<=s&&u+v+5n<a;v++){
    if(u+v===0n)continue;
    for(let x=0n;x+u<=t;x++)for(let y=0n;y+v<=s;y++){
     if(x+y&&plan(a,b,c,t,s,u,v,x,y,R,den,D)){counts.mixed++;continue byMultiplicity;}
    }
   }
  }
  failed.push([aa,bb,tt,Number(c),Number(s)]);
  }
 }
}
return {failed,counts};}
function fourDeadlines(data){
const C=53n,Q=60n,min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b,up=(a,b)=>(a+b-1n)/b;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
function mass(ds,counts){
 let L=C,den=Q;
 for(let i=0;i<ds.length;i++)if(counts[i]){
  if(ds[i]===0n)return [-1n,1n];
  L=L*ds[i]-counts[i]*den;den*=ds[i];
  let z=gcd(L<0n?-L:L,den);L/=z;den/=z;
 }
 return [L,den];
}
function covers(a,A,B,F,R,den,D,L,ld){
 if(A<=0n||F<=0n||L<=0n)return false;
 const gain=L*den*A*F-R*ld*a*B;
 if(gain<0n)return false;
 const P=a*(B/gcd(B,A)),err=F*(a-gcd(a,A))+a*(B-gcd(B,F));
 const firstSafe=gain>0n?up(L*den*err,gain):D+P;
 const end=min(D+P,max(D,firstSafe));
 for(let d=D;d<end;d=jump(d,a,A,B,F,end)){
  const f=(d*A/a)*F/B;
  if(!f||L*den*f<R*ld*d)return false;
 }
 return true;
}
function cutoff(a,ds,mult,R,den){
 const A=a-5n, vs=ds.map(d=>d*A/a), [L,ld]=mass(vs,mult);
 const gain=L*den*A-R*ld*a;
 if(gain<=0n||L<=0n)throw Error("no later deadline cutoff");
 const err=a-gcd(a,A),safe=up(L*den*err,gain),start=max(ds.at(-1)+1n,den/R+1n);
 return lastFailure(start,safe,a,A,L*den,R*ld);
}
function selects(mult,k,first=0){
 const rem=mult.slice();
 for(let i=first;i<rem.length&&k;i++){const u=min(k,rem[i]);rem[i]-=u;k-=u;}
 if(k)throw Error("more labels than selected");
 return rem;
}
function direct(a,ds,mult,R,den,D){
 const total=mult.reduce((x,y)=>x+y,0n);
 if(total<a&&covers(a,a-total,1n,1n,R,den,D,C,Q))return true;
 for(let m=5n;m<total&&m<a;m++){
  const A=a-m, vs=ds.map(d=>d*A/a), left=selects(mult,m), [L,ld]=mass(vs,left);
  if(covers(a,A,1n,1n,R,den,D,L,ld))return true;
 }
 return false;
}
function staged(a,ds,mult,R,den,D){
 const A=a-5n,xs=ds.map(d=>d*A/a),raw=selects(mult,5n);
 for(let pivot=1;pivot<xs.length;pivot++){
  const B=xs[pivot], available=raw.slice(pivot).reduce((x,y)=>x+y,0n);
  for(let k=1n;k<=available&&k<B;k++){
   const F=B-k, vs=xs.map(x=>x*F/B),left=selects(raw,k,pivot),[L,ld]=mass(vs,left);
   if(covers(a,A,B,F,R,den,D,L,ld))return true;
  }
 }
 return false;
}
const failed=[],counts={input:data.length,noFourth:0,cases:0,direct:0,staged:0};
for(const [aa,bb,tt,cc,ss] of data){
 const a=BigInt(aa),b=BigInt(bb),c=BigInt(cc),t=BigInt(tt),s=BigInt(ss);
 if(5n+t+s>a)throw Error("three-group head cannot round robin");
 const den0=Q*a*b*c,R0=C*a*b*c-Q*(5n*b*c+t*a*c+s*a*b);
 const upper=cutoff(a,[b,c],[t,s],R0,den0),start=max(c+1n,den0/R0+1n);
 if(start===upper)counts.noFourth++;
 for(let d=start;d<upper;d++){
  const intervals=groupedSkips(a,[a,b,c],[5n,t,s],d,R0,den0,(R0*d-1n)/den0);
  let ix=0;
  for(let n=1n;n*den0<R0*d;n++){
   if(ix<intervals.length&&intervals[ix][0]===n){
    const hi=intervals[ix++][1];counts.cases+=Number(hi-n+1n);n=hi;continue;
   }
  counts.cases++;
  const R=R0*d-n*den0,den=den0*d,D=max(d+1n,den/R+1n),ds=[a,b,c,d],mult=[5n,t,s,n];
  if(direct(a,ds,mult,R,den,D)){counts.direct++;continue;}
  if(staged(a,ds,mult,R,den,D)){counts.staged++;continue;}
  failed.push([aa,bb,tt,cc,ss,Number(d),Number(n)]);
  }
 }
}
return {failed,counts};}
function remainingTails(data){
const C=53n,Q=60n,min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b,up=(a,b)=>(a+b-1n)/b;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
function mass(ds,counts){
 let L=C,den=Q;
 for(let i=0;i<ds.length;i++)if(counts[i]){
  if(ds[i]===0n)return [-1n,1n];
  L=L*ds[i]-counts[i]*den;den*=ds[i];
  let z=gcd(L<0n?-L:L,den);L/=z;den/=z;
 }
 return [L,den];
}
function covers(a,A,B,F,R,den,D,L,ld){
 if(A<=0n||F<=0n||L<=0n)return false;
 const gain=L*den*A*F-R*ld*a*B;
 if(gain<0n)return false;
 const P=a*(B/gcd(B,A)),err=F*(a-gcd(a,A))+a*(B-gcd(B,F));
 const firstSafe=gain>0n?up(L*den*err,gain):D+P;
 const end=min(D+P,max(D,firstSafe));
 for(let d=D;d<end;d=jump(d,a,A,B,F,end)){
  const f=(d*A/a)*F/B;
  if(!f||L*den*f<R*ld*d)return false;
 }
 return true;
}
function cutoff(a,ds,mult,R,den){
 const A=a-5n, vs=ds.map(d=>d*A/a), [L,ld]=mass(vs,mult);
 const gain=L*den*A-R*ld*a;
 if(gain<=0n||L<=0n)throw Error("no later deadline cutoff");
 const err=a-gcd(a,A),safe=up(L*den*err,gain),start=max(ds.at(-1)+1n,den/R+1n);
 return lastFailure(start,safe,a,A,L*den,R*ld);
}
function selects(mult,k,first=0){
 const rem=mult.slice();
 for(let i=first;i<rem.length&&k;i++){const u=min(k,rem[i]);rem[i]-=u;k-=u;}
 if(k)throw Error("more labels than selected");
 return rem;
}
function direct(a,ds,mult,R,den,D){
 const total=mult.reduce((x,y)=>x+y,0n);
 if(total<a&&covers(a,a-total,1n,1n,R,den,D,C,Q))return true;
 for(let m=5n;m<total&&m<a;m++){
  const A=a-m, vs=ds.map(d=>d*A/a), left=selects(mult,m), [L,ld]=mass(vs,left);
  if(covers(a,A,1n,1n,R,den,D,L,ld))return true;
 }
 return false;
}
function staged(a,ds,mult,R,den,D){
 const A=a-5n,xs=ds.map(d=>d*A/a),raw=selects(mult,5n);
 for(let pivot=1;pivot<xs.length;pivot++){
  const B=xs[pivot], available=raw.slice(pivot).reduce((x,y)=>x+y,0n);
  for(let k=1n;k<=available&&k<B;k++){
   const F=B-k, vs=xs.map(x=>x*F/B),left=selects(raw,k,pivot),[L,ld]=mass(vs,left);
   if(covers(a,A,B,F,R,den,D,L,ld))return true;
  }
 }
 return false;
}


function intervalCovered(a,ds,mult,d,lo,hi,R,den){
 const bDen=den*d,RMax=R*d-lo*den,RMin=R*d-hi*den;
 const D=max(d+1n,bDen/RMax+1n), data=[...ds,d], small=[...mult,lo];
 const total=small.reduce((u,v)=>u+v,0n);
 function attempt(m){
  if(m>=a)return false;
  const A=a-m, vs=data.map(x=>x*A/a), ls=selects(small,m);
  const [L1,ld1]=mass(vs,ls);
  if(!covers(a,A,1n,1n,RMax,bDen,D,L1,ld1))return false;
  ls[ls.length-1]+=hi-lo;
  const [L2,ld2]=mass(vs,ls);
  return covers(a,A,1n,1n,RMin,bDen,D,L2,ld2);
 }
 if(attempt(total))return true;
 for(let m=5n;m<total&&m<a;m++)if(attempt(m))return true;
 return false;
}
const leftovers=[],stats={nodes:0,prunedDirect:0,prunedStaged:0,deepest:0,largestNext:0,intervals:0,skipped:0};
function walk(a,ds,mult,R,den){
 stats.nodes++;stats.deepest=Math.max(stats.deepest,ds.length);
 if(ds.length>14||stats.nodes>8_000_000){leftovers.push(ds.map(Number));return;}
 const start=max(ds.at(-1)+1n,den/R+1n);
 if(direct(a,ds,mult,R,den,start)){stats.prunedDirect++;return;}
 if(staged(a,ds,mult,R,den,start)){stats.prunedStaged++;return;}
 if(mult.reduce((x,y)=>x+y,0n)>a){leftovers.push(ds.map(Number));return;}
 const upper=cutoff(a,ds.slice(1),mult.slice(1),R,den);
 stats.largestNext=Math.max(stats.largestNext,Number(upper-1n));
 for(let d=start;d<upper;d++){
  const top=(R*d-1n)/den;
  function group(lo,hi){
   if(hi<lo)return;
   if(lo===hi){walk(a,[...ds,d],[...mult,lo],R*d-lo*den,den*d);return;}
   stats.intervals++;
   if(intervalCovered(a,ds,mult,d,lo,hi,R,den)){
    stats.skipped+=Number(hi-lo+1n);return;
   }
   const mid=(lo+hi)/2n;
   group(lo,mid);group(mid+1n,hi);
  }
  group(1n,top);
 }
}
for(const [aa,bb,tt,cc,ss,dd,nn] of data){
 const a=BigInt(aa),b=BigInt(bb),t=BigInt(tt),c=BigInt(cc),s=BigInt(ss),d=BigInt(dd),n=BigInt(nn);
 const den=Q*a*b*c*d,R=C*a*b*c*d-Q*(5n*b*c*d+t*a*c*d+s*a*b*d+n*a*b*c);
 walk(a,[a,b,c,d],[5n,t,s,n],R,den);
}
return {stats,leftovers};}

const expected=[{"a":62,"two":103,"threeCases":67861,"three":1521,"fourCases":715758,"four":7093,"deeperNodes":160214},{"a":63,"two":62,"threeCases":32050,"three":396,"fourCases":126668,"four":596,"deeperNodes":3561},{"a":64,"two":97,"threeCases":64859,"three":1278,"fourCases":601288,"four":5251,"deeperNodes":100307},{"a":65,"two":50,"threeCases":17059,"three":470,"fourCases":80455,"four":1186,"deeperNodes":6823},{"a":66,"two":92,"threeCases":62497,"three":921,"fourCases":437752,"four":2556,"deeperNodes":22596}];
const totals=[];
for(let a=62;a<=66;a++){
 const first=twoDeadlines(a,a), f=flexibleTwoDeadlines(first.missed),g=threeDeadlines(f.missed,true),h=fourDeadlines(g.failed),l=remainingTails(h.failed);
 if(l.leftovers.length)throw Error("unclosed row "+a);
 const row={a,two:f.missed.length,threeCases:g.counts.cases,three:g.failed.length,fourCases:h.counts.cases,four:h.failed.length,deeperNodes:l.stats.nodes};
 if(JSON.stringify(row)!==JSON.stringify(expected[a-62]))throw Error("unexpected totals "+a);
 totals.push(row);
}
function highMinimum(data){
const C=53n,Q=60n,max=(x,y)=>x>y?x:y,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const out=[];
for(const [aa,bb,tt] of data){
 const a=BigInt(aa),b=BigInt(bb),t=BigInt(tt),R=C*a*b-Q*(5n*b+t*a),den=Q*a*b,A=a-5n,B=b*A/a,L=C*B-Q*t,ld=Q*B;
 if(5n+t>a||R<=0n||L<=0n)throw Error("invalid head");
 const gap=L*den*A-R*ld*a;
 if(gap<=0n)throw Error("no linear upper bound");
 const q=L*den*(a-gcd(a,A)),safe=(q+gap-1n)/gap,D0=max(b+1n,den/R+1n);
 const D=lastFailure(D0,safe,a,A,L*den,R*ld);
 if(D>D0)out.push([aa,bb,tt,Number(D0),Number(D-1n)]);
}
const result={input:data.length,remaining:out.length,maxThird:Math.max(...out.map(r=>r.at(-1))),maxRelative:Math.max(...out.map(r=>r.at(-1)-r[0])),maxGap:Math.max(...out.map(r=>r[1]-r[0])),maxT:Math.max(...out.map(r=>r[2]))};
if(JSON.stringify(result)!==JSON.stringify({input:15788,remaining:15788,maxThird:212,maxRelative:62,maxGap:61,maxT:7}))throw Error("unexpected frontier");
return result;
}
console.log(JSON.stringify({totals,high:highMinimum(flexibleTwoDeadlines(twoDeadlines(67,150).missed).missed)}));
