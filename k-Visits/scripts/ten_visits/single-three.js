// Deterministic certificate discovery followed by independent exact verification.
// A search budget or construction failure cannot make a branch pass verification.
const ROOTS = [[3,4,5],[3,4,6],[3,4,7],[3,4,8],[3,5,5]];
function discover(){
function exact(d,budget=250000){
 const n=d.length,T=10*n,seen=new Set(),rem=Array(n).fill(10),due=d.slice(),out=[];
 let nodes=0;
 function walk(t){
  if(t>T)return true;
  if(++nodes>budget)return false;
  const ids=[];for(let i=0;i<n;i++)if(rem[i]){if(due[i]<t)return false;ids.push(i);}
  ids.sort((a,b)=>due[a]-due[b]||d[a]-d[b]||rem[a]-rem[b]);
  const key=ids.map(i=>String.fromCharCode(d[i],due[i]-t,rem[i])).join("");
  if(seen.has(key))return false;seen.add(key);
  for(const i of ids){let ct=0;for(const j of ids)if(due[j]<=due[i])ct+=Math.min(rem[j],1+Math.floor((due[i]-due[j])/d[j]));if(ct>due[i]-t+1)return false;}
  let prev=-1;
  for(const j of ids){if(prev>=0&&due[prev]===due[j]&&d[prev]===d[j]&&rem[prev]===rem[j])continue;prev=j;
   const x=due[j];due[j]=t+d[j];rem[j]--;out.push(String.fromCharCode(65+j));
   if(walk(t+1))return true;out.pop();rem[j]++;due[j]=x;if(nodes>budget)break;}
  return false;
 }
 const ok=walk(1);return {w:ok?out.join(""):null,nodes,seen:seen.size,exhausted:!ok&&nodes<=budget};
}
const C=53/60,S=37/42, masksMemo=new Map(),shapesMemo=new Map(),wordMemo=new Map();
function taskMasks(p,d,n){
 const key=[p,d,n].join(",");
 if(masksMemo.has(key))return masksMemo.get(key);
 const all=[];
 function walk(first,last,left,mask){
  if(left===0){if(first+p-last<=d)all.push(mask);return;}
  const lo=Math.max(last+1,p+first-d-(left-1)*d);
  for(let j=lo;j<=Math.min(last+d,p-left);j++)walk(first,j,left-1,mask|(1<<j));
 }
 for(let first=0;first<=p-n;first++)walk(first,first,n-1,1<<first);
 masksMemo.set(key,all);return all;
}
function shapes(core,p){
 const key=core.join(",")+":"+p;if(shapesMemo.has(key))return shapesMemo.get(key);
 const ans=new Map(),counts=core.map(d=>Math.ceil(p/d)),g=p-counts.reduce((a,b)=>a+b,0);
 if(g<1){shapesMemo.set(key,ans);return ans;}
 const masks=core.map((d,i)=>taskMasks(p,d,counts[i]));
 function walk(j,occupied,chosen){
  if(j===core.length){
   if(ans.has(occupied))return;
   const f=Array.from({length:p},(_,k)=>Number(!(occupied&(1<<k))));
   const min=[0];
   for(let r=1;r<p;r++){
    let best=g,cur=f.slice(0,r).reduce((a,b)=>a+b,0);
    for(let k=0;k<p;k++){best=Math.min(best,cur);cur+=f[(k+r)%p]-f[k];}
    min.push(best);
   }
   ans.set(occupied,{p,g,min,w:Array.from({length:p},(_,k)=>{const l=chosen.findIndex(m=>m&(1<<k));return l<0?"*":String.fromCharCode(65+l);}).join("")});return;
  }
  for(const m of masks[j])if(!(m&occupied)&&(j!==0||(m&1)))walk(j+1,m|occupied,[...chosen,m]);
 }
 walk(0,0,[]);shapesMemo.set(key,ans);return ans;
}
function budget(d){return C-d.reduce((a,b)=>a+1/b,0);}
function last(_,r){return Math.ceil(1/r-1e-8);}
function best(core,first,ceiling){
 const R=budget(core);
 let winner=null,bound=ceiling;
 if(core.length>5)return null;
 for(let p=2;p<=(core.length<=3?23:core.length===4?17:12);p++)for(const s of shapes(core,p).values()){
  const step=s.g*S-p*R;if(step<1e-12)continue;
  let D=first;
  for(let r=0;r<p;r++){
   const k=Math.ceil((r*R-s.min[r]*S)/step-1e-9);
   // At v=0 the density inequality would fail at d>0 anyway.
   D=Math.max(D,(k-1)*p+r+1);
  }
  if(D<bound)bound=D,winner={kind:"periodic",w:s.w,D};
 }
 return winner;
}
let seed=0x4041a132;
function draw(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
function schedule(d){
 const key=d.join(",");if(wordMemo.has(key))return wordMemo.get(key);
 for(let mode=0;mode<24;mode++){
  const rem=d.map(()=>10),due=d.slice(),out=[];
  for(let t=1;t<=10*d.length;t++){
   let pick=-1,best=Infinity;
   for(let j=0;j<d.length;j++)if(rem[j]){
    if(due[j]<t){pick=-1;break;}
    const z=due[j]*1000+(mode===0?d[j]:mode===1?-d[j]:mode===2?-100*rem[j]:(draw()%(1000+mode*470))-(mode%4)*350*rem[j]);
    if(z<best)pick=j,best=z;
   }
   if(pick<0)break;
   rem[pick]--;due[pick]=t+d[pick];out.push(String.fromCharCode(65+pick));
  }
  if(out.length===10*d.length){const w=out.join("");wordMemo.set(key,w);return w;}
 }
 const w=exact(d,40000).w;wordMemo.set(key,w);return w;
}
function finite(core,R){
 const lower=j=>Math.max(core.at(-1),Math.ceil(j/R-1e-8));
 if(R>.1+1e-12)return null;
 if(R<1e-12){const w=schedule(core);return w?{kind:"finite",padding:[],w}:null;}
 const pad=[];
 for(let h=0;h<=14;h++){
  if(10*(core.length+h)+1<=lower(h+1)){const w=schedule([...core,...pad]);if(w)return {kind:"finite",padding:pad.slice(),w};}
  pad.push(lower(h+1));
 }
 return null;
}
function solve(root,bounds={}){
 const records={}, failed=[], tally={finite:0,periodic:0,stream:0};
 let deepest=0, visited=0;
 function go(core){
  const key=core.join(","),R=budget(core);
  if(R< -1e-12)throw Error("negative density");
  deepest=Math.max(deepest,core.length);
  const x=finite(core,R);
  if(x){records[key]=x;tally.finite++;return;}
  const start=Math.max(core.at(-1),last(core,R));
  if(core.length>=(bounds.depth??8)||++visited>(bounds.nodes??1500)){
   failed.push([key,"budget"]);return;
  }
  const w=schedule(core);
  let rec=w?{kind:"stream",w,D:Math.max(start,Math.ceil(S*w.length/(S-R)+1e-9))}:null;
  rec=best(core,start,rec?.D??120)??rec;
  if(!rec){failed.push([key,"no-word"]);return;}
  records[key]=rec;tally[rec.kind]++;
  for(let d=start;d<rec.D;d++)go([...core,d]);
 }
 go(root);return {records,failed,tally,deepest};
}
const generated=new Map();
for(const i of [0,4,1,2,3]){
 const root=ROOTS[i],result=solve(root,{depth:9,nodes:12000});
 if(result.failed.length)throw Error("Uncovered prefixes: "+JSON.stringify(result.failed.slice(0,6)));
 generated.set(i,result.records);
}
const records=Object.assign({},...ROOTS.map((_,i)=>generated.get(i)));
const sizes=ROOTS.map((_,i)=>Object.keys(generated.get(i)).length);
return {records,sizes};
}
const {records,sizes}=discover();
const compact=JSON.stringify(Object.fromEntries(Object.entries(records).map(([k,v])=>[k,[v.kind[0],v.w,v.D??v.padding]])));
let hash=0xcbf29ce484222325n;
for(let i=0;i<compact.length;i++)hash=((hash^BigInt(compact.charCodeAt(i)))*0x100000001b3n)&0xffffffffffffffffn;
if(hash!==0xead9d028354d6ad8n)throw Error("Certificate fingerprint changed");
const CAP=[53n,60n], BACKEND=[37n,42n];
const ok=(c,m)=>{if(!c)throw Error(m);};
const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a;};
function subtract([a,b],[c,d]){const n=a*d-b*c,e=b*d,g=gcd(n,e);return [n/g,e/g];}
const densityBudget=core=>core.reduce((r,d)=>subtract(r,[1n,BigInt(d)]),CAP);
const ceil=(a,b)=>(a+b-1n)/b;
const atMost=([a,b],[c,d])=>a*d<=b*c;
const counts={nodes:0,finite:0,periodic:0,stream:0,actualVisits:0,calendarReturns:0,rangeChecks:0,deepest:0,mini:[]};
function auditWord(word, deadlines, cyclic){
 const starts=deadlines.map(()=>[]), idle=[];
 for(let i=0;i<word.length;i++){
  if(word[i]==="*"){idle.push(i);continue;}
  const j=word.charCodeAt(i)-65;
  ok(j>=0&&j<deadlines.length,"label outside core");
  starts[j].push(i+1);
 }
 for(let j=0;j<deadlines.length;j++){
  const A=starts[j],d=deadlines[j];
  if(cyclic){
   ok(A.length>0&&word.length+A[0]-A.at(-1)<=d,"cyclic wrap");
  }else{
   ok(A.length===10&&A[0]<=d,"first deadline/quota");
   counts.actualVisits+=10;counts.calendarReturns+=9;
  }
  for(let i=1;i<A.length;i++)ok(A[i]-A[i-1]<=d,"core return deadline");
 }
 return idle;
}
function checkPeriodic(word,core,D,R){
 const idle=auditWord(word,core,true);
 const F=idle.length,P=word.length,[n,b]=R;
 ok(F>0&&BigInt(F)*BACKEND[0]*b>=BigInt(P)*n*BACKEND[1],"period slope");
 for(let d=D;d<D+P;d++){
  const full=Math.floor(d/P),remain=d%P;
  let tail=F;
  for(let offset=0;offset<P;offset++){
   let free=0;
   for(let j=0;j<remain;j++)free+=Number(word[(offset+j)%P]==="*");
   tail=Math.min(tail,free);
  }
  const v=full*F+tail;
  ok(v>=1&&BigInt(v)*BACKEND[0]*b>=BigInt(d)*n*BACKEND[1],"periodic residue "+[core,d,v]);
  counts.rangeChecks++;
 }
}
const reached=new Set();
function visit(core){
 const key=core.join(","), rec=records[key], R=densityBudget(core),[n,b]=R;
 ok(!reached.has(key)&&rec&&n>=0n,"missing or negative node "+key);
 reached.add(key);counts.nodes++;counts.deepest=Math.max(counts.deepest,core.length);
 if(rec.kind==="finite"){
  counts.finite++;
  const ds=[...core,...rec.padding];
  ok(auditWord(rec.w,ds,false).length===0,"finite word must be compact");
  if(n===0n){ok(rec.padding.length===0,"zero budget padding");return;}
  ok(n*10n<=b,"append block slope");
  const lower=j=>Math.max(core.at(-1),Number(ceil(BigInt(j)*b,n)));
  rec.padding.forEach((d,j)=>ok(d<=lower(j+1),"padding deadline"));
  ok(rec.w.length+1<=lower(rec.padding.length+1),"first appended block");
  // Sortedness can dominate the first bound at small j. Check until the
  // reciprocal bound takes over; then its increments are at least ten.
  let j=rec.padding.length+1;
  while(ceil(BigInt(j)*b,n)<BigInt(core.at(-1))){
   const time=rec.w.length+1+10*(j-rec.padding.length-1);
   ok(time<=lower(j),"append before reciprocal bound takes over");j++;
  }
  ok(rec.w.length+1+10*(j-rec.padding.length-1)<=lower(j),"append at take-over");
  return;
 }
 ok(n>0n,"positive residual for nonfinite node");
 if(rec.kind==="periodic"){
  counts.periodic++;checkPeriodic(rec.w,core,rec.D,R);
 }else{
  ok(rec.kind==="stream","unknown certificate type");counts.stream++;
  const B=rec.w.length-auditWord(rec.w,core,false).length;
  ok(rec.D>B&&BigInt(rec.D-B)*BACKEND[0]*b>=BigInt(rec.D)*n*BACKEND[1],"finite calendar free bound");
 }
 for(let d=Math.max(core.at(-1),Number(ceil(b,n)));d<rec.D;d++)visit([...core,d]);
}

for(const root of ROOTS)visit(root);
ok(reached.size===Object.keys(records).length,"unused records");
console.log(JSON.stringify({roots:ROOTS.map((root,i)=>[root,sizes[i]]),fingerprint:hash.toString(16),...counts}));
