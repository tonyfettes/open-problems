function calendar(n,r,excesses){
 const b=excesses.length;
 if(r===0)return Array.from({length:3*n},(_,i)=>i%n);
 const sorted=excesses.map((c,i)=>[c,r+i]).sort((a,b)=>b[0]-a[0]);
 const [zCap,z]=sorted[0];
 const block=r+b;
 const equal=sorted.every(([c])=>c===zCap);
 if(equal&&block===n&&r===zCap*(b-1)){
   const used=Array(n).fill(0),out=[];
   let a=0,l=0;
   for(let t=1;out.length<3*n;t++){
     const id=t%(zCap+1)===0?r+l++%b:a++%r;
     if(used[id]<3){used[id]++;out.push(id);}
   }
   return out;
 }
 const rows=Array.from({length:3},()=>Array(n).fill(-1));
 if(zCap===1){
   rows[0][0]=r;
   for(let i=1;i<=r;i++){rows[0][2*i-1]=r+i;rows[0][2*i]=i-1;}
   rows[1]=rows[0].slice();
   for(let i=1;i<=r;i++)[rows[1][2*i-1],rows[1][2*i]]=[rows[0][2*i],rows[0][2*i-1]];
   rows[2]=rows[1].slice();
   for(let i=1;i<=r;i++)[rows[2][2*i-2],rows[2][2*i-1]]=[rows[1][2*i-1],rows[1][2*i-2]];
 }else if(b===1){
   for(let p=0;p<block;p++){rows[0][p]=Math.max(0,p-1);rows[1][p]=p;rows[2][p]=Math.min(p+1,r);}
 }else{
   const prefix=Math.min(r,zCap-1);
   let rem=r-prefix, fast=1, p=prefix+1;
   rows[0][0]=rows[0][1]=rows[1][0]=0;
   for(let j=2;j<p;j++)rows[0][j]=fast++;
   const old=sorted.slice(1);
   for(const [cap,id] of old){
     rows[0][p++]=id;
     const load=Math.min(rem,cap);
     for(let j=0;j<load;j++)rows[0][p++]=fast++;
     rem-=load;
   }
   if(p!==block||rem||fast!==r||block===n&&rows[0][n-1]<r)throw Error("block capacity");
   for(let j=0;j<block;j++){
     const id=rows[0][j];
     if(id>0&&id<r){rows[1][j-1]=id;rows[2][j-2]=id;}
   }
   for(let row=1;row<=2;row++){
     let index=0;
     for(let j=0;j<block;j++)if(rows[row][j]<0){
       rows[row][j]=index<row?z:old[index-row][1];
       index++;
     }
   }
 }
 const used=new Set(rows.flat().filter(id=>id>=0));
 const ordinary=Array.from({length:n},(_,id)=>id).filter(id=>!used.has(id));
 let i=0;
 for(let p=0;p<n;p++)if(rows[0][p]===-1){
   const id=ordinary[i++];
   for(const row of rows){if(row[p]!==-1)throw Error("inconsistent filler");row[p]=id;}
 }
 if(i!==ordinary.length)throw Error("unassigned filler");
 return rows.flat();
}
function eligible(n,r,excesses){
 if(r===0)return true;
 let denom=BigInt(n-1),numer=BigInt(r);
 for(const c of excesses){
  const gap=BigInt(n+c);
  [numer,denom]=[numer*gap-BigInt(c)*denom,denom*gap];
 }
 return numer<=0n;
}
function replay(n,r,excesses,days){
 if(days.length!==3*n)throw Error("wrong length");
 const dates=Array.from({length:n},()=>[]);
 for(let i=0;i<days.length;i++){
  const task=days[i];
  if(!Number.isInteger(task)||task<0||task>=n)throw Error("invalid task");
  dates[task].push(i+1);
 }
 dates.forEach((arr,i)=>{
  const d=i<r?n-1:n+(excesses[i-r]??0);
  if(arr.length!==3||arr.some((t,k)=>t-(arr[k-1]||0)>d))throw Error(JSON.stringify({n,r,excesses,task:i,arr,d}));
 });
}
function run(){
 let checked=0,heterogeneous=0,dense=0,denseHeterogeneous=0,maxB=0;
 function test(n,r,c){
  if(!eligible(n,r,c))return;
  replay(n,r,c,calendar(n,r,c));
  const mixed=r>0&&new Set(c).size>1;
  checked++;heterogeneous+=+mixed;dense+=+(r>0&&r+c.length===n);denseHeterogeneous+=+(mixed&&r+c.length===n);
  maxB=Math.max(maxB,c.length);
 }
 for(let n=2;n<=18;n++){
  function scan(c,j){
   for(let r=0;r<=n-c.length;r++)test(n,r,c);
   if(c.length>=Math.min(n,8))return;
   for(let k=j;k<=7;k++)scan([...c,k],k);
  }
  scan([],1);
 }
 let seed=1388;
 const next=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
 for(let j=0;j<20000;j++){
   const n=5+next()%496,b=1+next()%(n-1),r=j%4===0?n-b:next()%(n-b+1);
   const c=Array.from({length:b},()=>1+next()%(j%2===0?n*2:1400));
   test(n,r,c);
 }
 return {checked,heterogeneous,dense,denseHeterogeneous,maxB};
}

console.log(run());
