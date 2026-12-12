function schedule(n,short,b){
 const r=short.length;
 const h=short.map(d=>n-d);
 if(r===0)return Array.from({length:3*n},(_,j)=>j%n);
 const H=h.reduce((a,b)=>a+b,0),T=1+r+H;
 let next=1,invalid=false;
 for(let i=0;i<r;i++){
   next+=1+h[i];
   if(i>0&&next>short[i])invalid=true;
 }
 if(invalid){
   const k=h[0];
   if(!h.every(v=>v===k)||r+b!==n||b!==k*(r+1))throw Error("invalid dense boundary");
   const visits=Array(n).fill(0), out=[];
   let s=0,l=0;
   for(let day=1;out.length<3*n;day++){
     const id=day%(k+1)===0?s++%r:r+l++%b;
     if(visits[id]<3){visits[id]++;out.push(id);}
   }
   return out;
 }
 if(T>n||b<H+1||h[0]+1>short[0])throw Error("insufficient block capacity");
 let index=r;
 const G=h.map(k=>Array.from({length:k},()=>index++)),z=index;
 const row1=[0,...G[0],0],row2=[z,0,...G[0]];
 for(let i=1;i<r;i++){row1.push(...G[i],i);row2.push(i,...G[i]);}
 const row3=row2.slice();row3[1]=z;
 let pos=2+h[0];
 for(let i=1;i<r;i++){
   const at=pos-h[i];
   const longGroup=row2.slice(at,pos);
   if(row2[pos]!==i||longGroup.some(j=>j<r))throw Error("invalid swap");
   row3[at]=i;
   for(let j=0;j<h[i];j++)row3[at+1+j]=longGroup[j];
   pos+=1+h[i];
 }
 const outside=Array.from({length:n-T},(_,i)=>T+i);
 return [row1,row2,row3].flatMap(row=>[...row,...outside]);
}
function density(n,short,b){
 let a=BigInt(b),d=BigInt(n+1);
 for(const v of short){
   const den=BigInt(v),num=BigInt(n-v);
   [a,d]=[a*den-d*num,d*den];
 }
 return a>0n?1:a<0n?-1:0;
}
function verify(n,short,b,word){
 if(word.length!==3*n)throw Error("length");
 const prior=Array(n).fill(0),m=Array(n).fill(0);
 for(let t=1;t<=word.length;t++){
   const x=word[t-1],deadline=short[x]??(x<short.length+b?n+1:n);
   if(!Number.isInteger(x)||x<0||x>=n||t-prior[x]>deadline)throw Error(JSON.stringify({n,short,b,id:x,t,last:prior[x],deadline}));
   prior[x]=t;m[x]++;
 }
 if(m.some(x=>x!==3))throw Error("quota");
}
function run(){
 let total=0,tight=0,nonuniform=0,firstLate=0,wide=0,eg=null;
 function check(n,s,b){
   const sign=density(n,s,b);if(sign<0)return;
   const c=schedule(n,s,b);verify(n,s,b,c);
   let H=0,branch=false;
   s.forEach((d,i)=>{H+=n-d;if(i>0&&i+2+H>d)branch=true;});
   total++;tight+=+(sign===0);nonuniform+=+(new Set(s).size>1);firstLate+=+branch;wide+=+(s.length&&s[0]<n-2);
   if(eg===null&&sign===0&&new Set(s).size>1)eg={n,s:s.slice(),b,c};
 }
 for(let n=2;n<=50;n++){
  const s=[];
  function dfs(hi,H){
   for(let b=H+(s.length>0?1:0);b<=n-s.length;b++)check(n,s,b);
   if(s.length>=Math.min(8,n))return;
   for(let h=1;h<=hi&&H+h+1+s.length+1<=n;h++){
     s.push(n-h);dfs(h,H+h);s.pop();
   }
  }
  dfs(Math.min(9,n-1),0);
 }
 let state=138801;
 function next(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state;}
 for(let j=0;j<35000;j++){
   const n=5+next()%996,r=1+next()%(n-2),b=1+next()%(n-r);
   const s=Array.from({length:r},()=>n-1-next()%Math.max(1,Math.floor((n-r)/(r+1)))).sort((a,b)=>a-b);
   check(n,s,b);
 }
 return {total,tight,nonuniform,firstLate,wide,eg};
}

console.log(run());
