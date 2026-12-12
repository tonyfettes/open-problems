// Independent Hall-window witnesses for every feasible circular group order.
const maxima=[9,10,11],sym=["S","M","L"];
let seed=0x8416ac0b;
function draw(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
function ok(c,m){if(!c)throw Error(m);}
const ceil=(x,y)=>Math.floor((x+y-1)/y);
const rows=[];
for(const s of [1,2,3,4,5,10,23,64,125,257,1000]){
 const U=ceil(21758*s,990),V=ceil(19780*s,990),W9=ceil(17802*s,990);
 const target=ceil(25*s-U,2),T=30*s,N=10*s,cnt=[4*s,s,5*s];
 const stats={s,target,orders:0,feasible:0,assignments:0};
 function verify(types){
  stats.orders++;
  const sizes=types.map(z=>cnt[z]);
  let cases=[null];
  if(types.length===4){
   const n=sizes[0];
   cases=n<=16?Array.from({length:n-1},(_,i)=>i+1):[...new Set([1,2,Math.floor(n/4),Math.floor(n/2),Math.floor(3*n/4),n-2,n-1])];
  }
  for(const k of cases){
   if(k!==null){sizes[0]=k;sizes[3]=cnt[types[0]]-k;}
   const ds=types.flatMap((z,i)=>Array(sizes[i]).fill(maxima[z]*s));
   const L=ds.map(d=>Math.floor(989*d/990)+1),R=ds.map(d=>ceil(1978*d,990));
   for(let i=1;i<N;i++)L[i]=Math.max(L[i],L[i-1]+1);
   for(let i=N-2;i>=0;i--)R[i]=Math.min(R[i],R[i+1]-1);
   if(L.some((d,i)=>d>R[i]))continue;
   stats.feasible++;
   const label=types.map(z=>sym[z]).join("");
   for(let trial=0;trial<9;trial++){
    const m=L.slice(),n=trial%6;
    if(trial<6){for(let j=0;j<N;j++)m[j]=Math.floor(((5-n)*L[j]+n*R[j])/5);}
    else for(let j=0;j<N;j++){const l=j?Math.max(L[j],m[j-1]+1):L[j];m[j]=l+draw()%(R[j]-l+1);}
    ok(m.every((v,j)=>v>=L[j]&&v<=R[j]&&(!j||m[j-1]<v)),"invalid sampled anchors");
    const windows=[];
    for(let j=0;j<N;j++){
     const d=ds[j],v=m[j];
     windows.push([Math.max(1,v-d),Math.min(d,v-1)],[v,v],[v+1,Math.min(T,v+d)]);
    }
    const deficit=(a,b)=>windows.filter(([l,r])=>l>=a&&r<=b).length-(b-a+1);
    if(types.at(-1)===0){
     ok(deficit(1,W9)>=2*s,"short last block");
    }else{
     const q={SML:[0,0,10,U],SLM:[0,0,11,V],MSL:[s,6,11,U],MSLM:[sizes[0],6,11,V],LSML:[sizes[0],7,10,U],LMSL:[sizes[0]+s,6,11,U]}[label];
     ok(q!==undefined,"unexpected feasible circular order "+label);
     const [early,h,ell,W]=q;
     const x=m[ds.lastIndexOf(9*s)],right1=Math.max(W,x+9*s),right2=Math.max(W,x+h*s),left2=Math.min(x-ell*s+1,right2-18*s+1);
     const d1=deficit(1,right1),d2=deficit(left2,right2);
     ok(d1>=24*s+early-right1&&d2>=20*s-(right2-left2+1)&&Math.max(d1,d2)>=target,"two-windows Hall bound "+label);
    }
    stats.assignments++;
   }
  }
 }
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)if(a!==b){const c=3-a-b;verify([a,b,c]);verify([a,b,c,a]);}
 rows.push(stats);
}
console.log(JSON.stringify(rows));
