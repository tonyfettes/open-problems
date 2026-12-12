
const low=[[1,10,13],[2,11,20],[3,12,21],[5,14,23],[7,16,26],[4,15,25],[6,17,28],[9,18,29],[8,19,27],[null,22,24]];
const high=[[1,10,13],[2,11,20],[3,12,null],[5,14,23],[7,16,26],[4,15,25],[6,17,28],[9,18,27],[8,19,24],[null,21,22]];
const base=[9,9,9,9,10,11,11,11,11,11];
const ok=(x,m)=>{if(!x)throw Error(m);};
const ceil=(a,b)=>Math.floor((a+b-1)/b);
let checked=0;
for(const s of [1,2,3,4,5,44,45,64,125,257,1000]){
 const U=ceil(21758*s,990),r=22*s-U,used=new Set(),mid=[];
 for(let j=1;j<=s;j++)for(let i=0;i<base.length;i++){
  const d=base[i]*s,t=(j<=s-r?low:high)[i].map(x=>x===null?null:(x-1)*s+j);
  const [f,m,l]=t;
  ok(m>=Math.floor(989*d/990)+1&&m<=ceil(1978*d,990),"middle domain");
  ok(f===null||(f>=1&&f<=d&&m-f>=1&&m-f<=d),"first window");
  ok(l===null||(l>m&&l-m<=d&&l<=30*s),"last window");
  for(const x of t)if(x!==null){ok(!used.has(x),"collision");used.add(x);}
  mid.push([m,d]);checked++;
 }
 mid.sort((a,b)=>a[0]-b[0]);ok(mid.every(([m,d],i)=>(d===9*s)===(i<4*s)),"one initial short block");
 ok(used.size===29*s-r,"partial matching upper");
 const x=mid[4*s-1][0],B=Math.max(U,x+7*s),A=Math.min(x-11*s+1,B-18*s+1);
 const rows=[];
 for(const [m,d] of mid)rows.push([Math.max(1,m-d),Math.min(d,m-1)],[m,m],[m+1,Math.min(30*s,m+d)]);
 const deficit=(l,r)=>rows.filter(x=>x[0]>=l&&x[1]<=r).length-(r-l+1);
 ok(Math.max(deficit(1,Math.max(U,x+9*s)),deficit(A,B))>=ceil(24*s-U,2),"short-block lower");
}
console.log(JSON.stringify({checked}));
