// Independent exact counterexample check for ordered compact-phase initialization.
const ds=[9,9,9,9,10,11,11,11,11,11],T=3*ds.length,D=990n;
const F=t=>ds.reduce((a,d)=>{const x=BigInt(t)*(D/BigInt(d));return a+(x<3n*D?x:3n*D);},0n);
const low=ds.map(d=>Number(F(d)/D)+1),high=ds.map(d=>Number((F(2*d)+D-1n)/D));
const rho=ds.reduce((a,d)=>a+D/BigInt(d),0n);
function matching(m){
 const used=new Set(m),edges=[];
 for(let i=0;i<ds.length;i++){
  const d=ds[i],v=m[i];
  for(const [l,r] of [[Math.max(1,v-d),Math.min(d,v-1)],[v+1,Math.min(T,v+d)]]){
   const e=[];for(let t=l;t<=r;t++)if(!used.has(t))e.push(t);
   edges.push(e);
  }
 }
 const owner=Array(T+1).fill(-1);
 function match(i,seen){
  for(const t of edges[i]){
   if(seen.has(t))continue;seen.add(t);
   if(owner[t]<0||match(owner[t],seen)){owner[t]=i;return true;}
  }
  return false;
 }
 let size=0;for(let i=0;i<edges.length;i++)if(match(i,new Set()))size++;
 const slots=Array.from({length:ds.length},(_,i)=>[null,m[i],null]);
 owner.forEach((i,t)=>{if(i>=0)slots[Math.floor(i/2)][i%2?2:0]=t;});
 return [edges.length-size,slots];
}
function audit(ordered){
 let minInvD0=Infinity,minInvD1=Infinity;
 let n=0,best=Infinity,witness=null,slots=null;const hist={},chosen=[],taken=new Set();
 function walk(i){
  if(i===ds.length){
   n++;const [d,w]=matching(chosen);
   hist[d]=(hist[d]??0)+1;
   if(d<=1){
    let inv=0;
    for(let i=0;i<ds.length;i++)for(let j=i+1;j<ds.length;j++)
     if(ds[i]<ds[j]&&chosen[i]>chosen[j])inv++;
    minInvD1=Math.min(minInvD1,inv);
    if(d===0)minInvD0=Math.min(minInvD0,inv);
   }
   if(d<best){best=d;witness=chosen.slice();slots=w;}
   return;
  }
  const bound=i&&(ordered||ds[i]===ds[i-1])?Math.max(low[i],chosen[i-1]+1):low[i];
  for(let m=bound;m<=high[i];m++)if(!taken.has(m)){
   taken.add(m);chosen.push(m);walk(i+1);chosen.pop();taken.delete(m);
  }
 }
 walk(0);return {n,best,hist,witness,slots,minInvD0,minInvD1};
}
const ordered=audit(true),unordered=audit(false);
if(rho!==989n||ordered.n!==1001||ordered.best!==2||unordered.n!==91924||
   unordered.best!==0||unordered.hist[0]!==5||unordered.minInvD0!==6||unordered.minInvD1!==1)
 throw Error("unexpected anchor audit result");
console.log(JSON.stringify({rho:""+rho+"/"+D,domains:low.map((l,i)=>[l,high[i]]),ordered,unordered}));
