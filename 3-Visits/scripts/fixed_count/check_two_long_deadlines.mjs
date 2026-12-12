function calendar(p,d,a,b){
 const r=d.length;
 if(r===0)throw Error('use the previously verified unit-deficit construction');
 const gaps=d.map(x=>p-x),slots=[1];
 for(const h of gaps)slots.push(slots.at(-1)+h);
 const x=p-1,y=p;
 const short=Array.from({length:r},(_,i)=>i);
 const rows=[[0,...short],[...short,x],[...short.slice(1),y,x]];
 const word=[];
 for(const row of rows){
  let j=0,k=r;
  for(let date=1;date<=p;date++)word.push(date===slots[j]?row[j++]:k++);
 }
 return [...word,x,y,y];
}
function verify(p,d,a,b,word){
 const due=[...d,...Array(p-1-d.length).fill(p),a,b],times=due.map(()=>[]);
 if(word.length!==3*due.length)throw Error("length");
 word.forEach((id,i)=>times[id].push(i+1));
 times.forEach((days,id)=>{
   if(days.length!==3||days.some((v,j)=>v-(days[j-1]??0)>due[id]))throw Error(JSON.stringify({p,d,a,b,id,days,due}));
 });
}
function eligible(p,d,a,b){
 let v=1n,w=1n;
 for(const [m,n] of [...d.map(i=>[p-i,i]),[p,a],[p,b]]){
   v=v*BigInt(n)-w*BigInt(m);w*=BigInt(n);
 }
 return v>0n?1:v<0n?-1:0;
}
function run(){
 let checked=0,exact=0,largest=0,example=null;
 function check(p,d,a,b){
   if(d.length===0)return;
   const compare=eligible(p,d,a,b);if(compare<0)return;
   const c=calendar(p,d,a,b);verify(p,d,a,b,c);
   checked++;exact+=+(compare===0);largest=Math.max(largest,d.length);
   if(compare===0&&example===null&&d.length>=3&&a!==b)example={p,d,a,b,c};
 }
 for(let p=2;p<=21;p++){
   function all(d,start){
     for(let a=p+1;a<=3*p;a++)for(let b=a;b<=5*p;b++)check(p,d,a,b);
     if(d.length>=Math.min(p-1,4))return;
     for(let v=start;v<p;v++)all([...d,v],v);
   }
   all([],Math.floor(p/2)+1);
 }
 let state=7632;
 const next=()=>state=(Math.imul(state,1664525)+1013904223)>>>0;
 for(let j=0;j<8000;j++){
   const p=5+next()%496,r=next()%p,range=1+next()%Math.max(1,Math.floor(p/(r+1)));
   const d=Array.from({length:r},()=>p-1-next()%range).sort((a,b)=>a-b);
   const a=p+1+next()%(p*20),b=a+next()%(p*80);
   check(p,d,a,b);
 }
 return {checked,exact,largest,example};
}

console.log(run());
