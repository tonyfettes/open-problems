// Exact arithmetic and physical-match regressions for the scaled anchor family.
const base=[[2,11,20],[4,13,22],[6,15,24],[8,17,26],[9,19,29],[1,12,23],[3,14,25],[5,16,27],[7,18,28],[10,21,30]];
const lowInversion=[[1,10,19],[3,12,21],[5,14,23],[7,16,25],[8,18,28],[2,13,24],[4,15,26],[6,17,27],[9,20,30],[11,22,29]];
const ds0=[9,9,9,9,10,11,11,11,11,11];
let seed=0x98ac2115;
function random(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
const ok=(c,x)=>{if(!c)throw Error(x);};
const ceil=(x,y)=>Math.floor((x+y-1)/y);
function deficiency(ds,m){
 const T=3*ds.length,avail=Array.from({length:T+2},(_,i)=>i);
 function next(a){let j=a;while(avail[j]!==j)j=avail[j];while(a!==j){const b=avail[a];avail[a]=j;a=b;}return j;}
 for(const x of m)avail[x]=x+1;
 const jobs=[];
 for(let i=0;i<ds.length;i++){
  const d=ds[i],v=m[i];jobs.push([Math.max(1,v-d),Math.min(d,v-1)],[v+1,Math.min(T,v+d)]);
 }
 jobs.sort((a,b)=>a[1]-b[1]||a[0]-b[0]);
 let size=0;
 for(const [a,b] of jobs){const j=next(a);if(j<=b){avail[j]=next(j+1);size++;}}
 return 2*ds.length-size;
}
function audit(s){
 const ds=ds0.flatMap(d=>Array(s).fill(d*s));
 const lo=ds.map(d=>Math.floor(989*d/990)+1),hi=ds.map(d=>ceil(1978*d,990));
 const U=ceil(21758*s,990),J=U-18*s+1;
 const anchors=base.flatMap((a)=>Array.from({length:s},(_,i)=>(a[1]-1)*s+i+1));
 const result={s,U,orderedBound:ceil(25*s-U,2),orderedMinSeen:null,inversionBoundD1:Math.max(0,(24*s-U-1)*(2*s-1)-s*s),fixtures:0,positiveBounds:0};
 function validates(m,isOrdered){
  ok(new Set(m).size===ds.length&&m.every((v,i)=>v>=lo[i]&&v<=hi[i]),"anchor domain");
  const D=deficiency(ds,m);
  // Count cross-group inversions and separately the pairs used in the proof.
  const earlyLong=[],lateShort=[];
  const bins=[m.slice(0,4*s),m.slice(4*s,5*s),m.slice(5*s)];
  let I=0;
  function less(b,x){
   let l=0,r=b.length;while(l<r){const mid=(l+r)>>1;if(b[mid]<x)l=mid+1;else r=mid;}return l;
  }
  for(let j=0;j<3;j++)bins[j].sort((a,b)=>a-b);
  for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)for(const x of bins[i])I+=less(bins[j],x);
  for(let i=0;i<m.length;i++){
   if(i<4*s&&m[i]>U-9*s)lateShort.push(m[i]);
   if(i>=4*s&&m[i]<J+ds[i])earlyLong.push(m[i]);
  }
  ok(lateShort.length>=24*s-U-D&&earlyLong.length>=2*s-D,"Hall multiplicities");
  const lower=Math.max(0,24*s-U-D)*Math.max(0,2*s-D)-s*s;
  ok(I>=lower,"inversion lower bound");
  if(lower>0)result.positiveBounds++;
  if(isOrdered){
   const x=m[4*s-1],l=Math.max(1,Math.min(x-10*s+1,J)),r=Math.max(U,x+9*s);
   ok(D>=Math.max(24*s-r,20*s-(U-l+1))&&D>=result.orderedBound,"ordered Hall lower bound");
   result.orderedMinSeen=result.orderedMinSeen===null?D:Math.min(result.orderedMinSeen,D);
  }
  result.fixtures++;return [D,I];
 }
 const seed=validates(anchors,false);
 ok(seed[0]===0&&seed[1]===10*s*s,"lifted schedule");
 const r=22*s-U,calendar=[];
 for(let i=0;i<10;i++)for(let j=1;j<=s;j++){
  const box=j<=s-r?lowInversion[i]:base[i],w=box.map(t=>(t-1)*s+j),d=ds0[i]*s;
  ok(w[0]>=1&&w[0]<=d&&w[1]-w[0]<=d&&w[2]-w[1]<=d,"literal hybrid waits");
  calendar.push(w);
 }
 ok(new Set(calendar.flat()).size===30*s,"hybrid full calendar");
 const hybrid=validates(calendar.map(z=>z[1]),false);
 ok(hybrid[0]===0&&hybrid[1]===6*s*s+3*s*r+r*r,"hybrid upper bound");
 result.hybridInversions=hybrid[1];
 const m=anchors.slice();
 for(let trial=0;trial<32;trial++){
  for(let i=0;i<ds.length*2;i++){
   const a=random()%ds.length,b=random()%ds.length,x=m[a],y=m[b];
   if(y>=lo[a]&&y<=hi[a]&&x>=lo[b]&&x<=hi[b]){m[a]=y;m[b]=x;}
  }
  validates(m,false);validates(m.slice().sort((a,b)=>a-b),true);
 }
 return result;
}
const summary=[1,2,3,4,8,23,64,125,257,1000].map(audit);
console.log(JSON.stringify(summary));
