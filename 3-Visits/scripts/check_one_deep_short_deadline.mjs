function calendar(n,h,r,excess){
 const b=excess.length;
 const rows=Array.from({length:3},()=>Array(n).fill(-1));
 const use=(slots,blocks)=>{
  for(let row=0;row<3;row++)for(let j=0;j<slots.length;j++)rows[row][slots[j]-1]=blocks[row][j];
 };
 const short=Array.from({length:r-1},(_,i)=>i+1);
 if(b===1){
   const slots=[1,...Array.from({length:r},(_,i)=>1+h+i)];
   use(slots,[[0,0,...short],[0,...short,r],[...short,r,r]]);
 }else if(excess.every(c=>c===1)){
   const early=Array.from({length:h},(_,i)=>r+i), tail=Array.from({length:r-1},(_,i)=>r+h+i),z=r+h+r-1;
   const one=[0,...early,0];short.forEach((s,j)=>one.push(tail[j],s));
   const two=[z,0,...early];short.forEach((s,j)=>two.push(s,tail[j]));
   const three=[z,z,...early.slice(0,-1)];
   short.forEach((s,j)=>three.push(s,j===0?early.at(-1):tail[j-1]));
   three.push(r===1?early.at(-1):tail.at(-1));
   use(Array.from({length:one.length},(_,i)=>i+1),[one,two,three]);
 }else if(r<=n-3){
   const high=r+excess.indexOf(Math.max(...excess)),low=r+(high===r?1:0);
   const T=r+2;
   const slots=Array.from({length:T},(_,i)=>i+1);
   use(slots,[[0,0,0,...short],[low,high,...short,low],[high,...short,high,low]]);
 }else{
   if(r!==n-2||b!==2)throw Error("bad dense case");
   const high=r+excess.indexOf(Math.max(...excess)),low=r+(high===r?1:0);
   const period=n-1;
   const filler=Array.from({length:period},(_,i)=>i===0||i===h-1?-1:0);
   let j=0;for(let i=0;i<period;i++)if(filler[i]===0)filler[i]=short[j++];
   const blocks=[filler.slice(),filler.slice(),filler.slice()];
   blocks[0][0]=blocks[0][h-1]=blocks[1][0]=0;
   blocks[1][h-1]=blocks[2][h-1]=low;blocks[2][0]=high;
   return [...blocks.flat(),low,high,high];
 }
 const used=new Set(rows.flat().filter(x=>x>=0));
 const spare=Array.from({length:n},(_,i)=>i).filter(i=>!used.has(i));
 let k=0;for(let p=0;p<n;p++)if(rows[0][p]<0){
  for(let row=0;row<3;row++){if(rows[row][p]>=0)throw Error("row support");rows[row][p]=spare[k];}k++;
 }
 if(k!==spare.length)throw Error("filler count");
 return rows.flat();
}
function exactSign(n,h,r,c){
 const d=[n-h,...Array(r-1).fill(n-1),...c.map(i=>n+i),...Array(n-r-c.length).fill(n)];
 let nmr=1n,dnm=1n;
 for(const i of d){nmr=nmr*BigInt(i)-dnm;dnm*=BigInt(i);}
 return nmr>0n?1:nmr<0n?-1:0;
}
function verify(n,h,r,c,word){
 if(word.length!==3*n)throw Error("length");
 const visits=Array.from({length:n},()=>[]);
 for(let t=0;t<word.length;t++){
  const x=word[t];if(!Number.isInteger(x)||x<0||x>=n)throw Error("label");
  visits[x].push(t+1);
 }
 visits.forEach((days,id)=>{
  const d=id===0?n-h:id<r?n-1:n+(c[id-r]??0);
  if(days.length!==3||days.some((t,i)=>t-(days[i-1]||0)>d))throw Error(JSON.stringify({n,h,r,c,id,days,d}));
 });
}
function run(){
 const totals=[0,0,0,0],tight=[0,0,0,0],ex=[null,null,null,null];
 function check(n,h,r,c){
  if(c.length===0)return;
  const cmp=exactSign(n,h,r,c);if(cmp<0)return;
  const word=calendar(n,h,r,c);verify(n,h,r,c,word);
  const kind=c.length===1?0:c.every(v=>v===1)?1:r===n-2?3:2;
  totals[kind]++;tight[kind]+=+(cmp===0);
  if(cmp===0&&ex[kind]===null&&r>=2)ex[kind]={n,h,r,c,word};
 }
 for(let n=3;n<=17;n++)for(let h=2;h<n;h++){
   function dfs(c,start){
    for(let r=1;r<=n-c.length;r++)check(n,h,r,c);
    if(c.length>=Math.min(n-1,5))return;
    for(let j=start;j<=9;j++)dfs([...c,j],j);
   }
   dfs([],1);
 }
 let state=1388;
 function next(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state;}
 for(let j=0;j<22000;j++){
    const n=4+next()%497,h=2+next()%(n-2);
    const mode=j%4,b=mode===0?1:mode===3?2:1+next()%(n-1);
    const r=mode===3?n-2:1+next()%(n-b);
    const c=Array.from({length:b},()=>mode===1?1:1+next()%(20*n));
    check(n,h,r,c);
 }
 return {totals,tight,ex};
}

console.log(run());
