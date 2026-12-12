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

const m=[19,20,21,22,23,24,25,27,28,29,30,31,32,33,34,35,36,37,38,44],ds=ds0.flatMap(d=>[2*d,2*d]);
const m2=m.slice();m2[m2.length-1]=43;
console.log(JSON.stringify({d1:deficiency(ds,m),d2:deficiency(ds,m2)}));
for(const L of [1,2,24,45,100,500]){
 const U=ceil(43516*L,990),r=44*L-U,m0=[],d0=[];
 for(let i=0;i<ds.length;i++)for(let j=1;j<=L;j++){const x=((j<=L-r?m[i]:m2[i])-1)*L+j,deadline=ds[i]*L; 
 ok(x>=Math.floor(989*deadline/990)+1&&x<=ceil(1978*deadline,990),"anchor support");m0.push(x);d0.push(deadline);}
 ok(new Set(m0).size===m0.length,"distinct middles");
 for(const p of [8*L,10*L])ok(Math.max(...m0.slice(0,p))<Math.min(...m0.slice(p)),"cross groups ordered");
 const D=deficiency(d0,m0);
 ok(D<=3*L+r&&D>=ceil(50*L-U,2),"lifted bounds");
 console.log(JSON.stringify({s:2*L,L,r,D,upper:3*L+r,lower:ceil(50*L-U,2)}));
}
