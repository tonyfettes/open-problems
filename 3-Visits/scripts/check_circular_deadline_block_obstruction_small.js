function audit(s,maxRuns){
 const count=[4*s,s,5*s],dates=[9*s,10*s,11*s],T=30*s;
 const min=dates.map(d=>Math.floor(989*d/990)+1),max=dates.map(d=>Math.floor((1978*d+989)/990));
 let best=T,witness=null,slots=null,patterns=0,validPatterns=0,visited=0;
 const A=[];
 function verifyOrder(types){
  patterns++;
  const n=types.length,ds=types.map(k=>dates[k]),l=types.map(k=>min[k]),u=types.map(k=>max[k]);
  for(let i=1;i<n;i++)l[i]=Math.max(l[i],l[i-1]+1);
  for(let i=n-2;i>=0;i--)u[i]=Math.min(u[i],u[i+1]-1);
  if(l.some((d,i)=>d>u[i]))return;
  validPatterns++;
  function evaluate(i,prev,record=false){
   const jobs=[],free=Array(T+1).fill(true);free[0]=false;
   for(let j=0;j<n;j++){
    const d=ds[j],x=j<i?A[j]:Math.max(l[j],prev+1+j-i),y=j<i?A[j]:u[j];
    if(x>y)return T;
    jobs.push([Math.max(1,x-d),Math.min(d,y-1),j,0],[x+1,Math.min(T,y+d),j,2]);
    if(j<i)free[x]=false;else jobs.push([x,y,j,1]);
   }
   jobs.sort((p,q)=>p[1]-q[1]||p[0]-q[0]);
   let size=0;
   const ans=record?A.map(m=>[null,m,null]):null;
   for(const [a,b,j,k] of jobs)for(let t=a;t<=b;t++)if(free[t]){
    free[t]=false;size++;if(record)ans[j][k]=t;break;
   }
   const D=jobs.length-size;
   if(record&&D<best){best=D;witness={ds:ds.slice(),anchors:A.slice()};slots=ans;}
   return D;
  }
  const mid=l.map((a,j)=>Math.floor((a+u[j])/2));
  for(let j=0;j<n;j++)A[j]=mid[j];
  evaluate(n,0,true);
  function go(i,prev){
   if(best===0)return;
   if(++visited>3_000_000)return;
   if(i===n){evaluate(i,prev,true);return;}
   if(i&&evaluate(i,prev)>=best)return;
   const a=Math.max(l[i],prev+1),b=u[i],m=Math.max(a,Math.min(b,mid[i]));
   if(a>b)return;
   for(let delta=0;delta<=Math.max(b-m,m-a);delta++){
    if(m+delta<=b){A[i]=m+delta;go(i+1,A[i]);}
    if(delta&&m-delta>=a){A[i]=m-delta;go(i+1,A[i]);}
   }
  }
  go(0,0);
 }
 function patternsOf(n,types){
  if(types.length===n){
   const cnt=[0,0,0];
   for(const j of types)cnt[j]++;
   if(cnt.some(c=>c===0||c>2)||n===4&&types[0]!==types.at(-1))return;
   const split=cnt.indexOf(2);
   for(let k=split<0?0:1;k<(split<0?1:count[split]);k++){
    const order=[],used=new Set();
    for(const j of types){
     const v=j===split?(used.has(j)?count[j]-k:k):count[j];
     for(let a=0;a<v;a++)order.push(j);used.add(j);
    }
    verifyOrder(order);
   }
   return;
  }
  for(let k=0;k<3;k++)if(types.at(-1)!==k)patternsOf(n,[...types,k]);
 }
 for(let n=3;n<=maxRuns;n++)patternsOf(n,[]);
 return {s,maxRuns,best,witness,slots,patterns,validPatterns,visited,complete:visited<=3_000_000||best===0};
}
const data=[[1,2,20,15],[2,3,40,16],[3,5,60,22],[4,6,80,28]];
for(const [s,best,patterns,valid] of data){
 const q=audit(s,4);
 if(!q.complete||q.best!==best||q.patterns!==patterns||q.validPatterns!==valid)throw Error("unexpected "+JSON.stringify(q));
 console.log(JSON.stringify({s,best,patterns,valid,visited:q.visited}));
}
