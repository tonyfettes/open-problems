// Exact replay of the k >= 34 extension (new quotas k = 34 through 43).
// Run as documented in ../../notes/sharp_threshold/k_visits_34.md with Node.js 18 or later.
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

const Q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);const gcd=(x,y)=>y===0n?x:gcd(y,x%y);const g=gcd(a<0n?-a:a,b);return [a/g,b/g];};
const add=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
const sub=(x,y)=>add(x,[-y[0],y[1]]);
const mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]);
const gt=(x,y)=>x[0]*y[1]>y[0]*x[1];
const ceil=(a,b)=>{
  if (a < 0n || b <= 0n) throw Error("invalid ceil input");
  const result = Number((a+b-1n)/b);
  if (!Number.isSafeInteger(result)) throw Error("unsafe deadline");
  return result;
};
const density=ds=>ds.reduce((s,d)=>add(s,Q(1,d)),Q(0));
function frame(p,free){
 const n=free.length; const cache=[0];
 for(let d=1;d<p;d++){
  let m=n;
  for(let t=0;t<p;t++) {let c=0;for(let j=0;j<d;j++)if(free.includes((t+j)%p+1))c++;m=Math.min(m,c);}
  cache.push(m);
 }
 return {period:p,count:n,avail:d=>Math.floor(d/p)*n+cache[d%p]};
}
function template(word,ds){
 for(let i=0;i<ds.length;i++){
  const places=[...word].flatMap((c,j)=>c===String.fromCharCode(65+i)?[j+1]:[]);
  if(!places.length)throw Error("missing task");
  const gaps=places.map((x,j)=>(places[j+1]??(places[0]+word.length))-x);
  if(Math.max(...gaps)>ds[i])throw Error("invalid template "+word+" / "+ds);
 }
 return frame(word.length,[...word].flatMap((c,j)=>c==="*"?[j+1]:[]));
}
function bound(f,r,L=1,X=[]){
 if(!gt(r,Q(0)))return Q(0);
 const start=Math.max(L,ceil(r[1],r[0]));let max=Q(f.period,f.count);
 for(let i=0;i<f.period;i++){
  let d=start+i;while(X.includes(d))d+=f.period;
  const n=f.avail(d);if(!n)throw Error("zero available at "+d);
  const q=Q(d,n);if(gt(q,max))max=q;
 }
 return mul(r,max);
}

function verify34(certificate,finiteWords) {
  const cap=add(Q(5,6),Q(1,68)), p1=Q(5,6), p2=Q(17,20), zero=Q(0);
  const div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]);
  const assert=(ok,msg)=>{if(!ok)throw Error(msg);};
  const less=(x,y,desc)=>assert(gt(y,x),desc);
  const subcap=prefix=>sub(cap,density(prefix));
  const count={split:0,word:0,special:0};
  const seen=new Set();
  function verifyNode(core,lower) {
    const key=core.join(",");
    assert(!seen.has(key),"duplicate node "+key);
    seen.add(key);
    if(certificate.special[key]){
      count.special++;
      assert((key==="3,4,7,9"||Object.hasOwn(finiteWords,key)),"unknown special prefix");
      return;
    }
    const rec=certificate.records[key],spare=subcap(core);
    assert(rec&&gt(spare,zero),"missing or saturated node "+key);
    const min=Math.max(lower,ceil(spare[1],spare[0]));
    let last=min-1;
    if(rec.type==="word"){
      count.word++;
      const word=rec.word.replaceAll("H","*");
      const letters=new Set(word.replaceAll("*",""));
      assert(letters.size===core.length,"word labels "+key);
      const f=template(word,core);
      const t=div(spare,p1);
      const gain=sub(Q(f.count),mul(Q(f.period),t));
      less(zero,gain,"word limiting density "+key);
      for(let d=min;d<min+f.period;d++){
        const gap=sub(mul(Q(d),t),Q(f.avail(d)));
        if(gt(gap,zero)){
          last=Math.max(last,d+f.period*(ceil(gap[0]*gain[1],gap[1]*gain[0])-1));
        }
      }
    } else {
      assert(rec.type==="split"&&[1,4].includes(rec.minimum),"filter type "+key);
      count.split++;
      let active=core, rate=Q(1), loss=zero;
      for(const [a,m] of rec.filters){
        assert(1<=m&&m<a&&active.filter(d=>d===a).length>=m,"filter multiplicity "+key);
        let remain=m;
        active=active.filter(d=>d!==a||remain--<=0).map(d=>Math.floor((a-m)*d/a));
        const frac=Q(a-m,a);
        rate=mul(frac,rate);
        loss=add(mul(frac,loss),Q(a-1,a));
      }
      assert(active.every(d=>d>=rec.minimum),"backend minimum "+key);
      const rem=sub(rec.minimum===4?p2:p1,density(active));
      less(zero,rem,"backend budget "+key);
      const gap=sub(rate,div(spare,rem));
      less(zero,gap,"filter limiting density "+key);
      const through=Math.max(min,ceil(loss[0]*gap[1],loss[1]*gap[0]),
        ceil((BigInt(rec.minimum)*loss[1]+loss[0])*rate[1],loss[1]*rate[0]));
      for(let d=min;d<through;d++){
        const f=rec.filters.reduce((x,[a,m])=>Math.floor((a-m)*x/a),d);
        if(f<rec.minimum||gt(mul(Q(d),spare),mul(Q(f),rem)))last=d;
      }
    }
    for(let d=min;d<=last;d++)verifyNode([...core,d],Math.max(5,d));
  }
  verifyNode([3],4);
  assert(seen.size===Object.keys(certificate.records).length+Object.keys(certificate.special).length,"coverage count");
  // Other smallest-deadline cases, exactly as in the published proof.
  less(cap,p2,"minimum 4");
  less(mul(subcap([2]),Q(7,3)),p1,"one 2, no 3/5");
  less(cap,density([2,5,6]),"exclude 6 after 2/5");
  less(cap,density([2,5,5]),"exclude second 5 after 2");
  less(add(Q(1,2),mul(subcap([2,5]),Q(9,4))),p1,"2/5, no 3/7");
  less(mul(Q(3*53+1),subcap([2,5,7])),Q(1),"2/5/7 finite");
  template("ABAC",[2,5,7]);
  less(cap,density([3,3,5]),"third after 3/3");
  less(mul(Q(4),subcap([3,3])),p1,"two 3s");

  const initial="AAABACABDAABCAABDACBAACBA";
  const loop="DABCAB";
  const oriented=initial+loop.repeat(60);
  template(loop,[3,4,7,9]);
  const visitsA=Array.from(oriented).flatMap((c,j)=>c==="A"?[j+1]:[]);
  for(const [task,d] of [["A",3],["B",4],["C",7],["D",9]]){
    const v=[0,...Array.from(oriented).flatMap((x,j)=>x===task?[j+1]:[])];
    assert(v.slice(1).every((day,i)=>day-v[i]<=d),"oriented core "+task);
  }
  assert(initial.length===25&&initial.split("A").length-1===13&&loop[1]==="A"&&loop[4]==="A","A date formula");
  for(const [key,word] of Object.entries(finiteWords)) {
    const prefix=key.split(",").map(Number);
    assert(prefix[0]===3,"three-slot core "+key);
    template(word,prefix);
    for(let k=34;k<=43;k++){
      const r=sub(add(p1,Q(1,2*k-k%2)),density(prefix));
      if(gt(r,zero))less(mul(Q(3*(k+1)),r),Q(1),key+" deadline-three slots at "+k);
    }
  }
  for(let k=34;k<=43;k++){
    const first=3*k-12;
    assert(visitsA[k]===first,"first unneeded A slot at "+k);
    const r=sub(add(p1,Q(1,2*k-k%2)),density([3,4,7,9]));
    assert(ceil(r[1],r[0])>=first,"first tail deadline at "+k);
    assert(ceil(2n*r[1],r[0])>=2*(first-3),"later tail deadlines "+k);
    less(mul(Q(24),r),Q(1),"dyadic residue load "+k);
  }
  return count;
}

if (process.argv.length !== 3) {
  throw Error("usage: node verify_k_visits_34.mjs <pinned min3-certificate.json>");
}
const input = readFileSync(process.argv[2]);
const hash = createHash("sha256").update(input).digest("hex");
if (hash !== "bc2e4e0d4f75c15d912a0992810cfbc2dc1bec2d7e3fd3c9b1be1b9e2b8f2ecc") {
  throw Error("unexpected upstream certificate hash");
}
const sources = {
  upstream: JSON.parse(input),
  k44: JSON.parse(readFileSync(new URL("../../data/sharp_threshold/k_visits_44_supplement.json", import.meta.url))),
};
const delta = JSON.parse(readFileSync(new URL("../../data/sharp_threshold/k_visits_34_supplement.json", import.meta.url)));
const records = { ...delta.records };
for (const [prefix, [source, key]] of Object.entries(delta.references)) {
  if (Object.hasOwn(records, prefix)) throw Error("duplicate prefix " + prefix);
  const record = sources[source]?.[key];
  if (!record) throw Error("missing referenced record " + source + ":" + key);
  records[prefix] = record;
}
const count = verify34({ records, special: delta.special }, delta.finiteWords);
if (count.split !== 330 || count.word !== 242 || count.special !== 29) {
  throw Error("unexpected certificate counts");
}
console.log("Verified at 173/204:", count);
