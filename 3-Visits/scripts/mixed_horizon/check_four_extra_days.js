// Independent mixed-calendar checks for Sections 2-7. Run with node.
function check(w, s, B, C) {
  const {max, min, ceil, floor} = Math;
  const a=s.length, b=B.length, c=C.length, p=w-a, h=s.filter(Boolean).length;
  const t=3*w+4, z=floor(w/2)+2, q=w+1, m=a-h, M=s[a-1];
  const first=B[0], last=C[c-1], pen=C[c-2];
  const qualifies=k=>s.slice(-k).every((x,i)=>x>=i+1);
  // Skip the cases handled by cited results.
  if (a+b+c<=max(30,w+2) || b+c>=3*a || w>=4*(p+h) || !h) return;
  if (c<4 && b>=12) return;
  for (let k=1;k<=3;k++) if (qualifies(k) &&
    (c<4 ? b>=3*(4-k) : min(p,b)>=2*(4-k))) return;
  if (qualifies(4) || (M===1 && (c>=4 || !c || b<4))) return;
  const A=s.map(x=>w+x), d=A.concat(B,C);
  const omitted=B.map(x=>2*x+1).concat(C.flatMap(x=>[ceil(3*x/2),2*x+1]));
  if (omitted.sort((x,y)=>x-y).some((x,i)=>x<=t+i)) return;
  // Cheap rejection followed by an exact rational test.
  if (d.reduce((r,x)=>r+1/x,0)>1+1e-9) return;
  let num=0n, den=1n;
  for (const x of new Set(d)) {
    num=num*BigInt(x)+den*BigInt(d.filter(y=>x===y).length);
    den*=BigInt(x);
  }
  if (num>den) return;
  const bounds=d.flatMap(x=>[x,ceil(3*x/2),2*x+1]).sort((x,y)=>x-y);
  let horizon=0;
  bounds.forEach((x,i)=>{if(x<i+1) horizon=i+1});
  const retained=d.map(x=>[x,ceil(3*x/2),2*x+1].filter(y=>y<horizon).length);
  if(horizon!==t || retained.some((r,i)=>r!==(i<a?3:i<a+b?2:1)))
    throw Error('incorrect horizon');
  const trip=[], pairs=[], left=s.slice(), moves=new Map();
  const add=(...v)=>trip.push(v), pair=(...v)=>pairs.push(v);
  const range=(l,r)=>Array.from({length:max(0,r-l+1)},(_,i)=>l+i);
  const cols=(l,r,except=[],cut=w+1,shift=1)=>{
    for (const i of range(l,r)) if (!except.includes(i) && !moves.has(i))
      add(i,w+i+(i>=cut?1:0),2*w+i+(i>=cut?shift:0));
  };
  const early=n=>{for(let i=1;i<=n;i++) pair(2*i-1,2*i)};
  function reserve(...costs) {
    for(const x of costs) {
      const i=left.findIndex(y=>y>=x);
      if(i<0) throw Error('reserve');
      left.splice(i,1);
    }
  }
  function move(v,y,both=false) {
    while(v>y) {
      const l=left.pop();
      if(!l) throw Error('slack');
      const u=max(y,v-l);
      add(u,w+(both?v:u),2*w+v);
      moves.set(u,true);
      v=u;
    }
  }
  function layout() {
    if(M===1) {
      if (b===4) {
        for(let i=1;i<=3;i++) add(w+i-2,2*w+i-1,3*w+i);
        cols(4,w-2,[],z,2);
        pair(1,2); pair(w+2,2*w+z); pair(w+3,2*w+z+1); pair(w+z,t);
        return '2a';
      }
      const u=max(0,2*w-B[b-2]);
      if(h>=u+2) {
        const y=max(z+1,w-h+2);
        add(w,2*w+1,t-3); add(w+1,2*w+2,t-2);
        cols(p+1,w-1,[z],y);
        pair(1,2); pair(w+2,2*w+z); pair(w+3,2*w+y);
        pair(w+z,t-1); pair(w+y,t);
        if(b>5) pair(z,2*w+3);
        for(let i=4;i<=p;i++) pair(w+i,2*w+i);
        return '2b';
      }
      if(b!==8 || u<1 || u>3) throw Error('exception');
      const x=z-2, y=x+max(2,u);
      add(w+1,2*w+1,t-3); cols(4,w,[x,x+1,y]);
      pair(w+2,2*w+x+1); pair(w+3,2*w+y);
      pair(x+1,2*w+2); pair(w+x+1,t-2);
      pair(x,2*w+3); pair(w+x,t-1);
      pair(y,2*w+x); pair(w+y,t);
      return '2c';
    }
    if(h===1) {
      if(b===3) {
        add(w+1,2*w+1,t-1); cols(p+1,w,[z]);
        pair(1,2); pair(w+2,2*w+z); pair(w+z,t);
      } else {
        const Z=b===6?[z-1,z,z+1]:[z,z+1];
        add(w+1,2*w+1,t-Z.length); cols(p,w,Z);
        if(b===6) add(1,2,3);
        if(b===5) pair(1,2);
        Z.forEach((v,i)=>{pair(w+2+i,2*w+v);pair(w+v,t-Z.length+1+i)});
      }
      return '3a-'+b;
    }
    if (b>=2 && c>=4 && last>3*w) {
      add(w+1,2*w+1,t-2); add(w+2,2*w+2,t-1); cols(p+2,w,[z]);
      pair(w+z,t); pair(w+3,2*w+z); early(b-2);
      return '3b';
    }
    if (b>=2 || (b===1 && p && !qualifies(3))) {
      if (b===1 && pen>3*w && last>=3*w+3) {
        add(w+1,2*w+1,t-2); add(w+2,2*w+2,t);
        cols(p+3,w); pair(w+3,2*w+3);
        return '4b';
      }
      const tau=Number(b===1 && last>3*w);
      reserve(1,1,2);
      for(let i=1;i<=3;i++) add(w+i-1,2*w+i,3*w+i+tau);
      if (b>=2) {
        const y=min(w,B[b-2]-w), j=min(p-1,b-2);
        move(w,y,true); pair(w+3,2*w+y); pair(w+y,t);
        for(let i=4;i<=3+j;i++) pair(w+i,2*w+i);
        early(b-2-j);
      } else if (tau) {
        const y=min(w,first-w+3);
        move(w,y,true); pair(w+3,2*w+y);
      } else {
        move(w,z,true); move(z,min(z,last-2*w)); pair(w+z,t);
      }
      cols(p+3,w-1);
      return b>=2?'4a':tau?'4c':'4d';
    }
    if(qualifies(3)) {
      if(!b && last>3*w) {
        for(let i=1;i<=3;i++) add(w+i,2*w+i,3*w+i+1);
        cols(p+4,w);
        return '5a';
      }
      if (!b && p) {
        left.splice(-4);
        for(let i=1;i<=4;i++) add(w+i-1,2*w+i,3*w+i);
        move(w,last-2*w); cols(p+4,w-1);
        return '5b';
      }
      if(b===1) {
        left.splice(-3);
        for(let i=1;i<=3;i++) add(w+i,2*w+i,3*w+i);
        if(!p) {add(1,2,3);left.shift()}
        move(z,min(z,last-2*w)); pair(w+z,t);
        cols(max(4,p+3),w,[z]);
        return '5c';
      }
    }
    if(p) {
      const D=max(0,3*w-last,3*w-1-pen);
      for(let i=1;i<=4;i++) add(w+i-2,2*w+i-1,3*w+i);
      cols(p+3,w-2,[],w-1-D,2);
      return '6';
    }
    if(b && M>2) {
      add(1,2,q+1);
      for(let i=2;i<=m;i++) add(i+1,q+i,2*q+i-1);
      add(q+m+1,2*q+m,2*q+m+1);
      const j=max(m+2,2*q+1-first);
      for(let i=m+2;i<=q;i++) if(i!==j) add(i,q+i,2*q+i);
      pair(q+j,t); return '7a';
    }
    const pos=range(m,a-1), end=pos.splice(pos.findIndex(i=>s[i]>=2),1)[0];
    const before=pos.shift(), list=[-1,...pos.reverse(),before,end];
    const P=[b?0:last-2*w-4,...pos.map(i=>s[i]-1)];
    let unused=m;
    const rows=[list.slice(),list.slice(),list.slice()];
    for(let i=pos.length;i>=1;i--) {
      const n=min(P[i],P[i-1],unused);
      rows.forEach((row,j)=>row.splice(i+1-j,0,...range(unused-n,unused-1)));
      unused-=n;
    }
    if(unused) throw Error('capacity');
    for(let i=0;i<a;i++) add(...rows.map((row,j)=>2+j*q+row.indexOf(i)));
    if(b) pair(2,q+2);
    return '7b-'+b;
  }
  const tag=layout(), days=new Uint8Array(t+1);
  function audit(rows,deadlines) {
    const need=rows.map(row=>{
      let prev=0, cost=0;
      for(const i of row) {
        if(i<=prev || i>t || days[i]++) throw Error(tag+' overlap '+i);
        cost=max(cost,i-prev); prev=i;
      }
      return cost;
    }).sort((x,y)=>x-y);
    if(need.length!==deadlines.length || need.some((x,i)=>x>deadlines[i]))
      throw Error(tag+' waits '+JSON.stringify({need,deadlines}));
  }
  audit(trip,A); audit(pairs,B);
  audit(range(1,t).filter(i=>!days[i]).map(i=>[i]),C);
  return tag;
}
function run(limit=60) {
  const stats={}, examples={};
  const {max,min,floor,ceil}=Math;
  const copies=(n,x)=>Array(n).fill(x);
  for(let w=15;w<=limit;w++) for(let p=0;p<=floor((w+1)/2);p++)
    for(let b=0;b<=min(8,floor((3*p+4)/2));b++) {
      const c=3*p+4-2*b, a=w-p, t=3*w+4, u=floor((w+2)/2);
      if(a+b+c<=max(30,w+2) || b+c>=3*a || (b>=6 && c>=4 && p>=6)) continue;
      const bs=Array.from({length:b},(_,i)=>ceil((t+i)/2));
      const cs=Array.from({length:c},(_,i)=>ceil((2*t+2*i+1)/3));
      const choices=(arr,cuts)=>[...new Map(cuts.map(k=>{
        const list=arr.map(x=>max(x,k));
        return [list.join(),list];
      })).values()];
      const BC=choices(bs,[0,2*w-3,2*w-1,2*w+2]);
      const CC=choices(cs,[0,2*w+floor(w/2),3*w-1,3*w,3*w+1,3*w+3]);
      for(const B of BC) for(const C of CC) {
        const seen=new Set();
        const cost=B.concat(C).reduce((acc,d)=>acc+w/d,-p);
        const h0=max(1,floor(w/4)-p+1);
        for(const [v,top] of [[1,[]],[2,[]],[1,[u]],[1,[u,u]],[2,[u]],[3,[]]]) {
          const h1=max(h0,top.length,top.length+ceil((cost-top.length*u/(w+u))*(w+v)/v-1e-9));
          for(const h of new Set([h1,a-1])) {
            if(h>=a || (v===1 && !top.length && (c>=4 || !c || b<4))) continue;
            const S=copies(a-h,0).concat(copies(h-top.length,v),top);
            const id=S.join();
            if(seen.has(id)) continue;
            seen.add(id);
            try {
              const key=check(w,S,B,C);
              if(key) {
                stats[key]=(stats[key]||0)+1;
                if(!examples[key]) examples[key]=[w,S,B,C];
              }
            } catch(e){throw Error(JSON.stringify([w,S,B,C])+': '+e.message)}
          }
        }
      }
    }
  return {stats,examples,total:Object.values(stats).reduce((x,y)=>x+y,0)};
}

function checkEight(limit) {
  let checked=0;
  for(let w=25; w<=limit; w++) for(let u=1;u<=3;u++) {
    const x=Math.floor(w/2), y=x+Math.max(2,u), t=3*w+4;
    const days=new Uint8Array(t+1);
    function place(row,d) {
      let last=0;
      for (const i of row) {
        if (i<=last || i-last>d || i>t || days[i]++) throw Error([w,u,row,i,d]);
        last=i;
      }
    }
    for(let j=4;j<=w;j++) if(j!==x && j!==x+1 && j!==y)
      place([j,w+j,2*w+j],w);
    place([w+1,2*w+1,t-3],w+1);
    const pairs=[[w+2,2*w+x+1],[w+3,2*w+y],
      [x+1,2*w+2],[w+x+1,t-2],[x,2*w+3],[w+x,t-1],
      [y,2*w+x],[w+y,t]];
    pairs.forEach((row,i)=>place(row,i<6?Math.ceil((t+i)/2):2*w-u));
    for(let i=1;i<=3;i++) place([i],Math.ceil((2*(t+i)-1)/3));
    if(days.indexOf(0,1)!==-1) throw Error('gap');
    checked++;
  }
  return checked;
}
const report=run(60);
console.log(report.total,report.stats,checkEight(2000));
