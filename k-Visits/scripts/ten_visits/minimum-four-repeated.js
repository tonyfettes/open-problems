// Verify coverage of the 10-Visits minimum-four branch with at least two fours.
const records = {
  "4,4,5": {
    "kind": "periodic",
    "D": 12,
    "w": "AB*ACB*ABC*AB*C"
  },
  "4,4,5,6": {
    "kind": "finite",
    "padding": [],
    "w": "ABACBDABCABDACBADBCABDACBADBCABDCCDCCDDD"
  },
  "4,4,5,7": {
    "kind": "finite",
    "padding": [
      25,
      50,
      75,
      99
    ],
    "w": "BACBACDBABCABDCABACDBAECBADCBACBADCCDDDDDEFEEEEEEEEGFHFFFFFFFFGGGGGGGGGHHHHHHHHH"
  },
  "4,4,5,8": {
    "kind": "finite",
    "padding": [
      18,
      35,
      52,
      69
    ],
    "w": "ABACBDABCABCADBCAEBACDBACBADCBABCFDECCDDDDDGEEEEEEEHFEFFFFFFFFGGGGGGGHGGHHHHHHHH"
  },
  "4,4,5,9": {
    "kind": "periodic",
    "D": 15,
    "w": "ABDACB*ABCDAB*C"
  },
  "4,4,5,10": {
    "kind": "periodic",
    "D": 23,
    "w": "ABDACB*ABCDAB*C"
  },
  "4,4,5,10,13": {
    "kind": "finite",
    "padding": [
      156
    ],
    "w": "ABACBABCDABCEABCABDCABACEBADCBACBCEDCDEDDDDEDEEEEEFFFFFFFFFF"
  },
  "4,4,5,10,14": {
    "kind": "finite",
    "padding": [
      84,
      168,
      252
    ],
    "w": "CABCBABCADBACEBACBADBCABACEBADCBACCDEDDDDDEDEEEEEEFFFFFFFFFFGGGGGGGGGGHHHHHHHHHH"
  },
  "4,4,5,10,15": {
    "kind": "finite",
    "padding": [],
    "w": "AABCABCADBCABCEABCDABCABACABDECBCBCDEDDDDDDEEEEEEE"
  },
  "4,4,5,10,16": {
    "kind": "finite",
    "padding": [
      48
    ],
    "w": "ABACBABCADBACBAEBCADBACBABCABDCECCCDDDDEFDDDEEEEEEEFFFFFFFFF"
  },
  "4,4,5,10,17": {
    "kind": "finite",
    "padding": [
      41
    ],
    "w": "ABACBABCADBACBAEBCADBACBABCABDCECCCDFDDDEDDDEEEEEEEFFFFFFFFF"
  },
  "4,4,5,10,18": {
    "kind": "finite",
    "padding": [
      36
    ],
    "w": "BACBACBACDBACBAEBCADBCABCABCADBACEFCDDDDDDEDEEEEEEEFFFFFFFFF"
  },
  "4,4,5,10,19": {
    "kind": "finite",
    "padding": [
      33,
      66,
      98,
      131
    ],
    "w": "BABCABACBDACBABCEABDCABCABADCBAFCEDCCDDDDDDEEEEFGEEEEFFFFFFFFHGGGIGGGGGGHHHHHHHHHIIIIIIIII"
  },
  "4,4,5,10,20": {
    "kind": "finite",
    "padding": [
      30,
      60
    ],
    "w": "ABACBADBCABACBADCBAECBACBDABCFABCDCCEDDDDDDEFGEEEEEEEFFFFFFFFGGGGGGGGG"
  },
  "4,4,5,10,21": {
    "kind": "finite",
    "padding": [
      28,
      56,
      84
    ],
    "w": "BABCABDACBACBDACBEABCDABFCABDCABCAEDCCDDDFDEGDEEFEEEEEFHFFFFFFGGGGGGGGGHHHHHHHHH"
  },
  "4,4,5,10,22": {
    "kind": "stream",
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDEDDDDDDEEEEEEEE",
    "D": 53
  },
  "4,4,5,10,22,28": {
    "kind": "finite",
    "padding": [
      462,
      924,
      1386,
      1848,
      2310
    ],
    "w": "BACBACBDACBABCDABCEABCDABFCABDCABACEDCDDDFDDEEEFEEEEFEFFFFFFGGGGGGGGGGHHHHHHHHHHIIIIIIIIIIJJJJJJJJJJKKKKKKKKKK"
  },
  "4,4,5,10,22,29": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABACBDABCBACDBAECBADCBAFCBADCBAECDCDDDDFDEEEEFEEEEFFFFFFF"
  },
  "4,4,5,10,22,30": {
    "kind": "finite",
    "padding": [],
    "w": "BACBACDBACBACBDABCEABCDABFCABDCABACEDCDDDDFDEEEEFEEEEFFFFFFF"
  },
  "4,4,5,10,22,31": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABFCABDCEDDDDDDEFEEEEEEEFFFFFFFF"
  },
  "4,4,5,10,22,32": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABFCABDCEDDDDDDEFEEEEEEEFFFFFFFF"
  },
  "4,4,5,10,22,33": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABFCABDCEDDDDDDEFEEEEEEEFFFFFFFF"
  },
  "4,4,5,10,22,34": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCAFBCDEDDDDDDEEFEEEEEEFFFFFFFF"
  },
  "4,4,5,10,22,35": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABFCDEDDDDDDEEEEFEEEEFFFFFFFF"
  },
  "4,4,5,10,22,36": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABFCDEDDDDDDEEEEEFEEEFFFFFFFF"
  },
  "4,4,5,10,22,37": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCFDEDDDDDDEEEEEEEFEFFFFFFFF"
  },
  "4,4,5,10,22,38": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDFEDDDDDDEEEEEEEEFFFFFFFFF"
  },
  "4,4,5,10,22,39": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDFEDDDDDDEEEEEEEEFFFFFFFFF"
  },
  "4,4,5,10,22,40": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDFEDDDDDDEEEEEEEEFFFFFFFFF"
  },
  "4,4,5,10,22,41": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDFEDDDDDDEEEEEEEEFFFFFFFFF"
  },
  "4,4,5,10,22,42": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDFEDDDDDDEEEEEEEEFFFFFFFFF"
  },
  "4,4,5,10,22,43": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDFEDDDDDDEEEEEEEEFFFFFFFFF"
  },
  "4,4,5,10,22,44": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDFEDDDDDDEEEEEEEEFFFFFFFFF"
  },
  "4,4,5,10,22,45": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDEFDDDDDDEEEEEEEEFFFFFFFFF"
  },
  "4,4,5,10,22,46": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDEDFDDDDDEEEEEEEEFFFFFFFFF"
  },
  "4,4,5,10,22,47": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDEDFDDDDDEEEEEEEEFFFFFFFFF"
  },
  "4,4,5,10,22,48": {
    "kind": "finite",
    "padding": [
      59
    ],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDEDDFDDDDEGEEEEEEEFFFFGFFFFFGGGGGGGG"
  },
  "4,4,5,10,22,49": {
    "kind": "finite",
    "padding": [
      58
    ],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDEDDDFDDDGEEEEEEEEFGFFFFFFFFGGGGGGGG"
  },
  "4,4,5,10,22,50": {
    "kind": "finite",
    "padding": [
      56
    ],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDEDDDDFDDGEEEEEEEEFGFFFFFFGFFGGGGGGG"
  },
  "4,4,5,10,22,51": {
    "kind": "finite",
    "padding": [
      55
    ],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDEDDDDDFDGEEEEEEEEFGFFFFGFFFFGGGGGGG"
  },
  "4,4,5,10,22,52": {
    "kind": "finite",
    "padding": [
      54
    ],
    "w": "ABCABCABDCABCABCADBCAEBCABDCABCABCDEDDDDDDFGEEEEEEEEFGFFGFFGFFGFFGGGGG"
  },
  "4,4,5,11": {
    "kind": "periodic",
    "D": 15,
    "w": "AB*ACBDABC*ABCDAB*C"
  },
  "4,4,5,11,11": {
    "kind": "finite",
    "padding": [
      660,
      1320,
      1980,
      2640,
      3300,
      3960,
      4620,
      5280,
      5940
    ],
    "w": "ABCABACEBADCBACBEACBDACBAECBADBCAEBCDCEDEDEDEDEDEDFFFFFFFFFFGGGGGGGGGGHHHHHHHHHHIIIIIIIIIIJJJJJJJJJJKKKKKKKKKKLLLLLLLLLLMMMMMMMMMMNNNNNNNNNN"
  },
  "4,4,5,11,12": {
    "kind": "finite",
    "padding": [
      110
    ],
    "w": "ABACBACDBAECBACBDACBAECBADCBAECBADCBECDEDEDEDDEDEEFFFFFFFFFF"
  },
  "4,4,5,11,13": {
    "kind": "finite",
    "padding": [],
    "w": "ABCABCABDCABECABCADBCABECABDCABCABECDEDDEDDEDDEEEE"
  },
  "4,4,5,11,14": {
    "kind": "finite",
    "padding": [
      48
    ],
    "w": "ABCABCABDCABECABCADBCABCAEBCADBCABCEDFDEDDDEDDEEEEEFFFFFFFFF"
  },
  "4,4,5,9,14": {
    "kind": "finite",
    "padding": [],
    "w": "ABACBABCDABCAEBACDBACBACDBAECBABCDCCEDDDDDDEEEEEEE"
  },
  "4,4,5,10,12": {
    "kind": "finite",
    "padding": [],
    "w": "ABACBABCDABECABACBDABCAEBACBDABCECCDCEDDDEDDDEEEEE"
  },
  "4,4,5,10,22,27": {
    "kind": "finite",
    "padding": [],
    "w": "ABACBABCADBACBACEBADCBABCFABCDABCCCEDDDDDDDFEEEEEEFEEFFFFFFF"
  }
};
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
visit([4,4,5]);ok(reached.size===Object.keys(records).length,"unused records");
const R=densityBudget([4,4]), times=([a,b],[c,d])=>[a*c,b*d];
for(let t=0;t<=2;t++){
 const tail=subtract(R,[BigInt(t),7n]),ratio=t===2?[11n,5n]:[9n,4n];
 const [a,b]=times(tail,ratio),rho=[a*3n+b*BigInt(t),3n*b];
 ok(atMost(rho,t===2?CAP:BACKEND),"no five, "+t+" sevens");
 counts.mini.push(Number(rho[0])/Number(rho[1]));
}
ok(atMost(times(densityBudget([4,4,4]),[11n,2n]),BACKEND),"three fours");
ok(densityBudget([4,4,5,5])[0]<0n&&densityBudget([4,4,7,7,7])[0]<0n&&densityBudget([4,4,7,7,10])[0]<0n,"small-count exclusions");
checkPeriodic("A***",[4],22,densityBudget([4]));
checkPeriodic("A**",[3],14,densityBudget([3]));
checkPeriodic("A*AB*A*B",[3,4],22,densityBudget([3,4]));
console.log(JSON.stringify(counts));
