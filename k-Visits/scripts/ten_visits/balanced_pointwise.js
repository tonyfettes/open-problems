// Exact pointwise test in the range 5 <= a <= 150. All integers are small.
let pairs=0,certified=0;
for(let a=5;a<=150;a++)for(let t=1;60*t<=53*a;t++){
  pairs++;
  const r=53*a-60*t;
  let good=37*60*a*(a-t)>=42*a*r;
  for(let d=a+1;d<=2*a;d++)if(42*d*r>37*60*a*Math.floor(d*(a-t)/a))good=false;
  if(good)certified++;
  else if(t>=10)throw Error("high multiplicity not certified");
}
if(pairs!==9923||certified!==8855)throw Error("unexpected grid totals");
console.log(JSON.stringify({pairs,certified}));
