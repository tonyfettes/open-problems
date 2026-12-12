// Strict density 53/60, assuming a counterexample with globally fewest tasks.
// Each batch owns its cache and its cutoffs. The later three-copy batches use
// finite head replays and additional pivots. Minimum 17 also pairs staged plans.
module.exports = function verifyRows(rows, copies, options) {
  return createSearch(copies, 'paired', options).verifyPaired(rows);
};

// Earlier certificates count different searches. Preserve the original
// traversal, including the node budget and which multiplicities are grouped.
// daily: scan each date and multiplicity; tails: group only after four dates;
// grouped: also group at the third and fourth dates; paired: tighten cutoffs.
function createSearch(copies, mode, {finiteHeads = false, stagedPairs = false} = {}) {
  const daily = mode === 'daily';
  const paired = mode === 'paired';
  const nodeLimit = daily ? 2_000_000 : mode === 'tails' ? 12_000_000 : 8_000_000;
  const secondFactor = copies === 3n ? 3n : 2n;
  const headCache = new Map();
  function finiteHead(ds, mult) {
    const jobs = ds.flatMap((x, i) => Array.from({length: Number(mult[i])}, () => Number(x)));
    const n = jobs.length;
    if (!jobs.every(Number.isSafeInteger)) throw Error('unsafe deadline conversion');
    if (n <= jobs[0]) return true;
    const key = jobs.join(',');
    if (headCache.has(key)) return headCache.get(key);
    const T = n * 10;
    function valid(w) {
      if (w.length !== T) return false;
      const prev = Array(n).fill(0), cnt = Array(n).fill(0);
      for (let i = 0; i < T; i++) {
        const j = w[i];
        if (i + 1 - prev[j] > jobs[j]) return false;
        cnt[j]++;
        prev[j] = i + 1;
      }
      return cnt.every(x => x === 10);
    }
    let seed = 9282143;
    function random() {
      seed ^= seed << 13;
      seed ^= seed >>> 17;
      seed ^= seed << 5;
      return seed >>> 0;
    }
    for (let mode = 0; mode < 32; mode++) {
      const due = jobs.slice(), left = jobs.map(() => 10), w = [];
      for (let day = 1; day <= T; day++) {
        let k = -1, score = Infinity;
        for (let j = 0; j < n; j++)
          if (left[j]) {
            if (due[j] < day) {
              k = -1;
              break;
            }
            const z = due[j] * 1000 +
                (mode === 0     ? jobs[j] :
                     mode === 1 ? -jobs[j] :
                     mode === 2 ? -100 * left[j] :
                                  (random() % (1000 + mode * 470)) - (mode % 4) * 350 * left[j]);
            if (z < score) {
              score = z;
              k = j;
            }
          }
        if (k < 0) break;
        left[k]--;
        due[k] = day + jobs[k];
        w.push(k);
      }
      if (valid(w)) {
        headCache.set(key, true);
        return true;
      }
    }
    const due = jobs.slice(), left = jobs.map(() => 10), w = [], memo = new Set();
    let nodes = 0;
    function visit(day) {
      if (day > T) return true;
      if (++nodes > 200000) return false;
      const ids = [];
      for (let i = 0; i < n; i++)
        if (left[i]) {
          if (due[i] < day) return false;
          ids.push(i);
        }
      ids.sort((a, b) => due[a] - due[b] || jobs[a] - jobs[b] || left[a] - left[b]);
      const state = ids.map(i => String.fromCharCode(jobs[i], due[i] - day, left[i])).join('');
      if (memo.has(state)) return false;
      memo.add(state);
      for (const i of ids) {
        let needs = 0;
        for (const j of ids)
          if (due[j] <= due[i])
            needs += Math.min(left[j], 1 + Math.floor((due[i] - due[j]) / jobs[j]));
        if (needs > due[i] - day + 1) return false;
      }
      let prev = -1;
      for (const j of ids) {
        if (prev >= 0 && due[j] === due[prev] && jobs[j] === jobs[prev] && left[j] === left[prev])
          continue;
        prev = j;
        const old = due[j];
        due[j] = day + jobs[j];
        left[j]--;
        w.push(j);
        if (visit(day + 1)) return true;
        w.pop();
        left[j]++;
        due[j] = old;
        if (nodes > 200000) break;
      }
      return false;
    }
    const ok = visit(1) && valid(w);
    headCache.set(key, ok);
    return ok;
  }
  function finiteCut(ds, mult, R, den) {
    if (!finiteHead(ds, mult)) throw Error('no exact finite head ' + [ds, mult]);
    const B = 10n * mult.reduce((x, y) => x + y, 0n), g = 53n * den - 60n * R;
    if (g <= 0n) throw Error('finite head has no positive slope');
    const bound = (B * 53n * den + g - 1n) / g;
    return bound > ds.at(-1) ? bound : ds.at(-1) + 1n;
  }
  // Jump between changes in the two integer deletions. In between, each
  // later original day adds one free day and the density inequality improves.
  function jump(d, p, A, B, F, end) {
    if (daily) return d + 1n;
    const m = p - A, k = B - F, x = d * A / p;
    let next = end;
    if (m) {
      const c = d - x, v = c * p / m + 1n;
      if (v < next) next = v;
    }
    if (k) {
      const c = x - x * F / B, v = d + c * B / k + 1n - x;
      if (v < next) next = v;
    }
    if (next <= d) throw Error('nonadvancing window check');
    return next;
  }
  function lastFailure(start, safe, a, A, Ld, Rd) {
    let D = start;
    if (daily) {
      for (let d = start; d < safe; d++)
        if (Ld * (d * A / a) < Rd * d) D = d + 1n;
      return D;
    }
    const slope = Ld - Rd;
    if (slope <= 0n) throw Error('nonpositive local slope');
    for (let d = start; d < safe;) {
      const next = jump(d, a, A, 1n, 1n, safe), gap = Rd * d - Ld * (d * A / a);
      if (gap > 0n) {
        const goodAt = d + (gap + slope - 1n) / slope;
        D = goodAt < next ? goodAt : next;
      }
      d = next;
    }
    return D;
  }
  const C = 53n, Q = 60n, min = (a, b) => a < b ? a : b, max = (a, b) => a > b ? a : b,
        up = (a, b) => (a + b - 1n) / b;
  const gcd = (a, b) => {
    while (b) [a, b] = [b, a % b];
    return a;
  };

  // Shared exact arithmetic for grouped intervals, fourth deadlines and deeper tails.
  function mass(ds, counts) {
    let L = C, den = Q;
    for (let i = 0; i < ds.length; i++)
      if (counts[i]) {
        if (ds[i] === 0n) return [-1n, 1n];
        L = L * ds[i] - counts[i] * den;
        den *= ds[i];
        let z = gcd(L < 0n ? -L : L, den);
        L /= z;
        den /= z;
      }
    return [L, den];
  }
  function covers(a, A, B, F, R, den, D, L, ld) {
    if (A <= 0n || F <= 0n || L <= 0n) return false;
    const gain = L * den * A * F - R * ld * a * B;
    if (gain < 0n) return false;
    const P = a * (B / gcd(B, A)), err = F * (a - gcd(a, A)) + a * (B - gcd(B, F));
    const firstSafe = gain > 0n ? up(L * den * err, gain) : D + P;
    const end = min(D + P, max(D, firstSafe));
    for (let d = D; d < end; d = jump(d, a, A, B, F, end)) {
      const f = (d * A / a) * F / B;
      if (!f || L * den * f < R * ld * d) return false;
    }
    return true;
  }
  function cutoff(a, ds, mult, R, den) {
    const A = a - copies, vs = ds.map(d => d * A / a), [L, ld] = mass(vs, mult);
    const gain = L * den * A - R * ld * a;
    if (finiteHeads) {
      if (gain <= 0n || L <= 0n) return finiteCut([a, ...ds], [copies, ...mult], R, den);
    } else {
      if (gain <= 0n || L <= 0n) throw Error('no later deadline cutoff');
    }
    const err = a - gcd(a, A), safe = up(L * den * err, gain),
          start = max(ds.at(-1) + 1n, den / R + 1n);
    return lastFailure(start, safe, a, A, L * den, R * ld);
  }
  function selects(mult, k, first = 0) {
    const rem = mult.slice();
    for (let i = first; i < rem.length && k; i++) {
      const u = min(k, rem[i]);
      rem[i] -= u;
      k -= u;
    }
    if (k) throw Error('more labels than selected');
    return rem;
  }
  function direct(a, ds, mult, R, den, D) {
    const total = mult.reduce((x, y) => x + y, 0n);
    if (!daily && total < a && covers(a, a - total, 1n, 1n, R, den, D, C, Q)) return true;
    const stop = daily ? total + 1n : total;
    for (let m = copies; m < stop && m < a; m++) {
      const A = a - m, vs = ds.map(d => d * A / a), left = selects(mult, m),
            [L, ld] = mass(vs, left);
      if (covers(a, A, 1n, 1n, R, den, D, L, ld)) return true;
    }
    return false;
  }
  function staged(a, ds, mult, R, den, D) {
    const A = a - copies, xs = ds.map(d => d * A / a), raw = selects(mult, copies);
    for (let pivot = 1; pivot < xs.length; pivot++) {
      const B = xs[pivot], available = raw.slice(pivot).reduce((x, y) => x + y, 0n);
      for (let k = 1n; k <= available && k < B; k++) {
        const F = B - k, vs = xs.map(x => x * F / B), left = selects(raw, k, pivot),
              [L, ld] = mass(vs, left);
        if (covers(a, A, B, F, R, den, D, L, ld)) return true;
      }
    }
    return false;
  }
  function intervalCovered(a, ds, mult, d, lo, hi, R, den) {
    const bDen = den * d, RMax = R * d - lo * den, RMin = R * d - hi * den;
    const D = max(d + 1n, bDen / RMax + 1n), data = [...ds, d], small = [...mult, lo];
    const total = small.reduce((u, v) => u + v, 0n);
    function attempt(m) {
      if (m >= a) return false;
      const A = a - m, vs = data.map(x => x * A / a), ls = selects(small, m);
      const [L1, ld1] = mass(vs, ls);
      if (!covers(a, A, 1n, 1n, RMax, bDen, D, L1, ld1)) return false;
      ls[ls.length - 1] += hi - lo;
      const [L2, ld2] = mass(vs, ls);
      return covers(a, A, 1n, 1n, RMin, bDen, D, L2, ld2);
    }
    if (attempt(total)) return true;
    for (let m = copies; m < total && m < a; m++)
      if (attempt(m)) return true;
    return false;
  }

  function groupedSkips(a, ds, mult, d, R, den, top) {
    if (daily || mode === 'tails') return [];
    const intervals = [];
    function check(lo, hi) {
      if (lo >= hi) return;
      if (intervalCovered(a, ds, mult, d, lo, hi, R, den)) {
        intervals.push([lo, hi]);
        return;
      }
      const m = (lo + hi) / 2n;
      check(lo, m);
      check(m + 1n, hi);
    }
    check(1n, top);
    return intervals;
  }

  // Enumerate the first two distinct deadlines.
  function twoDeadlines(lo, hi) {
    function direct(a, m, n, den, D) {
      if (n <= 0n) return true;
      if (m >= a || C * den * (a - m) < Q * a * n) return false;
      for (let d = D; d < D + a; d = jump(d, a, a - m, 1n, 1n, D + a))
        if (C * den * (d * (a - m) / a) < Q * n * d) return false;
      return true;
    }
    function inherited(a, b, t, u, k, R, den, D) {
      const A = a - copies - u, B = b * A / a, free = B - k, left = t - u - k;
      if (A <= 0n || free <= 0n || left < 0n) return false;
      const L = C * free - Q * left, ld = Q * free;
      if (L <= 0n) return false;
      const gain = L * den * A * free - R * ld * a * B;
      if (gain < 0n) return false;
      const P = a * (B / gcd(B, A));
      const err = free * (a - gcd(a, A)) + a * (B - gcd(B, free));
      const firstSafe = gain > 0n ? up(L * den * err, gain) : D + P;
      const end = min(D + P, max(D, firstSafe));
      for (let d = D; d < end; d = jump(d, a, A, B, free, end)) {
        const projected = (d * A / a) * free / B;
        if (projected < 1n || L * den * projected < R * ld * d) return false;
      }
      return true;
    }
    const missed = [], rows = new Map(), counts = {base: 0, charged: 0, double: 0, mixed: 0};
    for (let a = BigInt(lo); a <= BigInt(hi); a++) {
      const R = C * a - copies * Q, den = Q * a;
      for (let b = a + 1n; b <= secondFactor * a; b++) {
        if (b * R <= den || direct(a, copies, R, den, b)) continue;
        for (let t = 1n; t * den < b * R; t++) {
          let old = false;
          for (let k = 1n; k <= t && k + copies < a; k++) {
            const n = R * b - k * den, dr = den * b;
            if (n <= 0n ||
                direct(a, copies + k, n, dr, max(b + (k === t ? 1n : 0n), dr / n + 1n))) {
              old = true;
              break;
            }
          }
          if (old) continue;
          counts.base++;
          const tail = R * b - t * den, dr = den * b, D = max(b + 1n, dr / tail + 1n);
          let pass = false;
          for (let u = 0n; u <= t && u + copies < a; u++)
            if (inherited(a, b, t, u, 0n, tail, dr, D)) {
              pass = true;
              counts.charged++;
              break;
            }
          if (pass) continue;
          const B = (a - copies) * b / a;
          for (let k = 1n; k <= t && k < B; k++)
            if (inherited(a, b, t, 0n, k, tail, dr, D)) {
              pass = true;
              counts.double ++;
              break;
            }
          if (pass) continue;
          for (let u = 1n; u <= t && u + copies < a && !pass; u++) {
            const C0 = (a - copies - u) * b / a;
            for (let k = 1n; k + u <= t && k < C0; k++)
              if (inherited(a, b, t, u, k, tail, dr, D)) {
                pass = true;
                counts.mixed++;
                break;
              }
          }
          if (pass) continue;
          missed.push([Number(a), Number(b), Number(t)]);
          rows.set(Number(a), (rows.get(Number(a)) ?? 0) + 1);
        }
      }
    }
    const summary = {
      ...counts,
      remaining: missed.length,
      rows: rows.size,
      minA: missed[0]?.[0],
      minGap: missed.length ? Math.min(...missed.map(([a, b]) => b - a)) : null,
      maxGap: missed.length ? Math.max(...missed.map(([a, b]) => b - a)) : null,
      minMultiplicity: missed.length ? Math.min(...missed.map(([, , t]) => t)) : null,
      maxMultiplicity: missed.length ? Math.max(...missed.map(([, , t]) => t)) : null
    };
    return {missed, summary};
  }
  function flexibleTwoDeadlines(data) {
    function plan(a, b, t, p, mA, mB, moreA, moreB, R, den, D) {
      const m = mA + mB, A = p - m;
      if (A <= 0n || (m === 0n && moreA + moreB === 0n)) return false;
      const z = a * A / p, y = b * A / p;
      const k = moreA + moreB, B = moreA ? z : y;
      if (B <= k) return false;
      const free = B - k, d1 = z * free / B, d2 = y * free / B;
      const l1 = copies - mA - moreA, l2 = t - mB - moreB;
      if ((l1 && d1 === 0n) || (l2 && d2 === 0n)) return false;
      const v1 = d1 || 1n, v2 = d2 || 1n;
      const L = C * v1 * v2 - Q * l1 * v2 - Q * l2 * v1, ld = Q * v1 * v2;
      if (L <= 0n) return false;
      const gain = L * den * A * free - R * ld * p * B;
      if (gain < 0n) return false;
      const P = p * (B / gcd(B, A));
      const err = free * (p - gcd(p, A)) + p * (B - gcd(B, free));
      const firstSafe = gain > 0n ? up(L * den * err, gain) : D + P;
      const end = min(D + P, max(D, firstSafe));
      for (let d = D; d < end; d = jump(d, p, A, B, free, end)) {
        const f = (d * A / p) * free / B;
        if (f < 1n || L * den * f < R * ld * d) return false;
      }
      return true;
    }
    const missed = [], counts = {same: 0, forward: 0, reverse: 0};
    outer: for (const [aa, bb, tt] of data) {
      const a = BigInt(aa), b = BigInt(bb), t = BigInt(tt), den = Q * a * b,
            R = C * a * b - Q * copies * b - Q * t * a, D = max(b + 1n, den / R + 1n);
      for (let x = 0n; x <= copies; x++)
        for (let u = 0n; u <= t; u++) {
          if (plan(a, b, t, a, x, u, 0n, 0n, R, den, D)) {
            counts.same++;
            continue outer;
          }
        }
      for (let x = 0n; x <= copies; x++)
        for (let u = 0n; u <= t; u++) {
          for (let k = 1n; k <= t - u; k++)
            if (plan(a, b, t, a, x, u, 0n, k, R, den, D)) {
              counts.forward++;
              continue outer;
            }
        }
      for (let u = 1n; u <= t; u++) {
        if (plan(a, b, t, b, 0n, u, 0n, 0n, R, den, D)) {
          counts.reverse++;
          continue outer;
        }
        for (let k = 1n; k <= copies; k++)
          if (plan(a, b, t, b, 0n, u, k, 0n, R, den, D)) {
            counts.reverse++;
            continue outer;
          }
      }
      missed.push([aa, bb, tt]);
    }
    return {missed, counts};
  }

  function threeDeadlines(data, extra, patched) {
    function cutoff(a, b, t, R, den) {
      const A = a - copies, B = b * A / a, L = C * B - Q * t, ld = Q * B;
      const gain = L * den * A - R * ld * a;
      if (finiteHeads) {
        if (gain <= 0n || L <= 0n) return finiteCut([a, b], [copies, t], R, den);
      } else {
        if (gain <= 0n || L <= 0n) throw Error('no third deadline cutoff');
      }
      const err = a - gcd(a, A), safe = up(L * den * err, gain);
      const start = max(b + 1n, den / R + 1n);
      return lastFailure(start, safe, a, A, L * den, R * ld);
    }
    function plan(a, b, c, t, s, mB, mC, kB, kC, R, den, D) {
      const A = a - copies - mB - mC, B = b * A / a, Z = c * A / a, k = kB + kC;
      const P0 = kB ? B : Z, free = P0 - k;
      if (A <= 0n || B <= 0n || Z <= 0n || free <= 0n) return false;
      const b0 = B * free / P0, c0 = Z * free / P0;
      const leftB = t - mB - kB, leftC = s - mC - kC;
      if (leftB < 0n || leftC < 0n || (leftB && b0 === 0n) || (leftC && c0 === 0n)) return false;
      const vb = b0 || 1n, vc = c0 || 1n;
      const L = C * vb * vc - Q * (leftB * vc + leftC * vb), ld = Q * vb * vc;
      if (L <= 0n) return false;
      const gain = L * den * A * free - R * ld * a * P0;
      if (gain < 0n) return false;
      const period = a * (P0 / gcd(P0, A));
      const err = free * (a - gcd(a, A)) + a * (P0 - gcd(P0, free));
      const firstSafe = gain > 0n ? up(L * den * err, gain) : D + period;
      const end = min(D + period, max(D, firstSafe));
      for (let d = D; d < end; d = jump(d, a, A, P0, free, end)) {
        const f = (d * A / a) * free / P0;
        if (f < 1n || L * den * f < R * ld * d) return false;
      }
      return true;
    }
    const failed = [], counts = {
      triples: data.length,
      zeroThird: 0,
      cases: 0,
      keep: 0,
      common: 0,
      staged: 0,
      mixed: 0
    };
    for (const [aa, bb, tt] of data) {
      const a = BigInt(aa), b = BigInt(bb), t = BigInt(tt);
      if (finiteHeads) {
        if (!finiteHead([a, b], [copies, t])) throw Error('two-group head failed exact replay');
      } else {
        if (copies + t > a) throw Error('two-group head cannot round robin');
      }
      const den0 = Q * a * b, R0 = C * a * b - Q * copies * b - Q * t * a;
      const upper =
                patched ? BigInt(patched.get([aa, bb, tt].join(','))) : cutoff(a, b, t, R0, den0),
            start = max(b + 1n, den0 / R0 + 1n);
      if (start === upper) counts.zeroThird++;
      for (let c = start; c < upper; c++) {
        const intervals = groupedSkips(a, [a, b], [copies, t], c, R0, den0, (R0 * c - 1n) / den0);
        let ix = 0;
        byMultiplicity: for (let s = 1n; s * den0 < R0 * c; s++) {
          if (ix < intervals.length && intervals[ix][0] === s) {
            const hi = intervals[ix++][1];
            counts.cases += Number(hi - s + 1n);
            s = hi;
            continue;
          }
          counts.cases++;
          const R = R0 * c - s * den0, den = den0 * c, D = max(c + 1n, den / R + 1n);
          if (plan(a, b, c, t, s, 0n, 0n, 0n, 0n, R, den, D)) {
            counts.keep++;
            continue;
          }
          for (let u = 0n; u <= t && u + copies < a; u++)
            for (let v = 0n; v <= s && u + v + copies < a; v++) {
              if (u + v && plan(a, b, c, t, s, u, v, 0n, 0n, R, den, D)) {
                counts.common++;
                continue byMultiplicity;
              }
            }
          for (let x = 0n; x <= t; x++)
            for (let y = 0n; y <= s; y++) {
              if (x + y && plan(a, b, c, t, s, 0n, 0n, x, y, R, den, D)) {
                counts.staged++;
                continue byMultiplicity;
              }
            }
          if (extra) {
            for (let u = 0n; u <= t && u + copies < a; u++)
              for (let v = 0n; v <= s && u + v + copies < a; v++) {
                if (u + v === 0n) continue;
                for (let x = 0n; x + u <= t; x++)
                  for (let y = 0n; y + v <= s; y++) {
                    if (x + y && plan(a, b, c, t, s, u, v, x, y, R, den, D)) {
                      counts.mixed++;
                      continue byMultiplicity;
                    }
                  }
              }
          }
          failed.push([aa, bb, tt, Number(c), Number(s)]);
        }
      }
    }
    return {failed, counts};
  }
  function nextCutoff(a, ds, mult, R, den) {
    const limit = cutoff(a, ds.slice(1), mult.slice(1), R, den);
    if (!paired) return limit;
    return pairUpper(ds, mult, R, den, sharpenedUpper(a, ds, mult, R, den, limit));
  }

  function fourDeadlines(data) {
    const failed = [], counts = {input: data.length, noFourth: 0, cases: 0, direct: 0, staged: 0};
    for (const [aa, bb, tt, cc, ss] of data) {
      const a = BigInt(aa), b = BigInt(bb), c = BigInt(cc), t = BigInt(tt), s = BigInt(ss);
      if (finiteHeads) {
        if (!finiteHead([a, b, c], [copies, t, s]))
          throw Error('three-group head failed exact replay');
      } else {
        if (copies + t + s > a) throw Error('three-group head cannot round robin');
      }
      const den0 = Q * a * b * c, R0 = C * a * b * c - Q * (copies * b * c + t * a * c + s * a * b);
      const upper = nextCutoff(a, [a, b, c], [copies, t, s], R0, den0);
      const start = max(c + 1n, den0 / R0 + 1n);
      if (start === upper) counts.noFourth++;
      for (let d = start; d < upper; d++) {
        const intervals =
            groupedSkips(a, [a, b, c], [copies, t, s], d, R0, den0, (R0 * d - 1n) / den0);
        let ix = 0;
        for (let n = 1n; n * den0 < R0 * d; n++) {
          if (ix < intervals.length && intervals[ix][0] === n) {
            const hi = intervals[ix++][1];
            counts.cases += Number(hi - n + 1n);
            n = hi;
            continue;
          }
          counts.cases++;
          const R = R0 * d - n * den0, den = den0 * d, D = max(d + 1n, den / R + 1n),
                ds = [a, b, c, d], mult = [copies, t, s, n];
          if (direct(a, ds, mult, R, den, D)) {
            counts.direct++;
            continue;
          }
          if (staged(a, ds, mult, R, den, D)) {
            counts.staged++;
            continue;
          }
          failed.push([aa, bb, tt, cc, ss, Number(d), Number(n)]);
        }
      }
    }
    return {failed, counts};
  }

  // Continue recursively when the fourth deadline does not close the branch.
  function remainingTails(data) {
    const leftovers = [],
          stats = {nodes: 0, prunedDirect: 0, prunedStaged: 0, deepest: 0, largestNext: 0};
    if (!daily) Object.assign(stats, {intervals: 0, skipped: 0});
    function walk(a, ds, mult, R, den) {
      stats.nodes++;
      stats.deepest = Math.max(stats.deepest, ds.length);
      if (ds.length > 14 || stats.nodes > nodeLimit) {
        leftovers.push(ds.map(Number));
        return;
      }
      const start = max(ds.at(-1) + 1n, den / R + 1n);
      if (direct(a, ds, mult, R, den, start)) {
        stats.prunedDirect++;
        return;
      }
      if (staged(a, ds, mult, R, den, start)) {
        stats.prunedStaged++;
        return;
      }
      if (finiteHeads) {
        if (!finiteHead(ds, mult)) {
          leftovers.push({deadlines: ds.map(Number), counts: mult.map(Number)});
          return;
        }
      } else {
        if (mult.reduce((x, y) => x + y, 0n) > a) {
          leftovers.push(ds.map(Number));
          return;
        }
      }
      const upper = nextCutoff(a, ds, mult, R, den);
      stats.largestNext = Math.max(stats.largestNext, Number(upper - 1n));
      for (let d = start; d < upper; d++) {
        const top = (R * d - 1n) / den;
        if (daily) {
          for (let n = 1n; n <= top; n++)
            walk(a, [...ds, d], [...mult, n], R * d - n * den, den * d);
          continue;
        }
        function group(lo, hi) {
          if (hi < lo) return;
          if (lo === hi) {
            walk(a, [...ds, d], [...mult, lo], R * d - lo * den, den * d);
            return;
          }
          stats.intervals++;
          if (intervalCovered(a, ds, mult, d, lo, hi, R, den)) {
            stats.skipped += Number(hi - lo + 1n);
            return;
          }
          const mid = (lo + hi) / 2n;
          group(lo, mid);
          group(mid + 1n, hi);
        }
        group(1n, top);
      }
    }
    for (const [aa, bb, tt, cc, ss, dd, nn] of data) {
      const a = BigInt(aa), b = BigInt(bb), t = BigInt(tt), c = BigInt(cc), s = BigInt(ss),
            d = BigInt(dd), n = BigInt(nn);
      const den = Q * a * b * c * d,
            R = C * a * b * c * d -
          Q * (copies * b * c * d + t * a * c * d + s * a * b * d + n * a * b * c);
      walk(a, [a, b, c, d], [copies, t, s, n], R, den);
    }
    return {stats, leftovers};
  }


  function upper(a, b, t) {
    const R = C * a * b - Q * (copies * b + t * a), den = Q * a * b, D0 = max(b + 1n, den / R + 1n);
    let D = 100000n, best = null;
    function candidate(p, x, y, k, l) {
      const A = p - x - y;
      if (A <= 0n || x + y + k + l === 0n) return;
      const va = a * A / p, vb = b * A / p, B = k ? va : vb, F = B - k - l;
      if (F <= 0n) return;
      const fa = va * F / B, fb = vb * F / B, ra = copies - x - k, rb = t - y - l;
      if ((ra && !fa) || (rb && !fb)) return;
      const ua = fa || 1n, ub = fb || 1n, L = C * ua * ub - Q * (ra * ub + rb * ua),
            ld = Q * ua * ub;
      const g = L * den * A * F - R * ld * p * B;
      if (g <= 0n || L <= 0n) return;
      const E = F * (p - gcd(p, A)) + p * (B - gcd(B, F)), safe = (L * den * E + g - 1n) / g;
      let now = D0;
      for (let d = D0; d < safe; d = jump(d, p, A, B, F, safe)) {
        const f = d * A / p * F / B, next = jump(d, p, A, B, F, safe);
        const fail = R * ld * d - L * den * f;
        if (fail > 0n) {
          const slope = L * den - R * ld, goodAt = d + (fail + slope - 1n) / slope;
          now = min(goodAt, next);
          if (now >= D) return;
        }
      }
      if (now < D) {
        D = now;
        best = [p, x, y, k, l];
      }
    }
    candidate(a, copies, 0n, 0n, 0n);
    if (finiteHeads) {
      if (!best) D = finiteCut([a, b], [copies, t], R, den);
    } else {
      if (!best) throw Error('missing base cutoff');
    }
    const orig = D;
    for (let x = 0n; x <= copies && D > D0; x++)
      for (let y = 0n; y <= t && D > D0; y++) {
        candidate(a, x, y, 0n, 0n);
        for (let k = 0n; k <= copies - x && D > D0; k++)
          for (let l = 0n; l <= t - y && D > D0; l++)
            if (k + l) candidate(a, x, y, k, l);
      }
    for (let y = 1n; y <= t && D > D0; y++) {
      candidate(b, 0n, y, 0n, 0n);
      for (let k = 1n; k <= copies && D > D0; k++) candidate(b, 0n, y, k, 0n);
    }
    return [Number(D0), Number(D), Number(orig)];
  }


  function sharpenedUpper(a, ds, mult, R, den, limit) {
    const start = max(ds.at(-1) + 1n, den / R + 1n), count = mult.reduce((x, y) => x + y, 0n);
    let best = limit;
    function candidate(p, A, B, F, vs, left) {
      if (A <= 0n || F <= 0n) return;
      let L = C, ld = Q;
      for (let i = 0; i < vs.length; i++)
        if (left[i]) {
          if (vs[i] <= 0n) return;
          L = L * vs[i] - left[i] * ld;
          ld *= vs[i];
          const g = gcd(L < 0n ? -L : L, ld);
          L /= g;
          ld /= g;
        }
      const Ll = L * den, Rr = R * ld, g = Ll * A * F - Rr * p * B;
      if (L <= 0n || g < 0n) return;
      const period = p * (B / gcd(B, A));
      const error = F * (p - gcd(p, A)) + p * (B - gcd(B, F));
      const safe = g > 0n ? (Ll * error + g - 1n) / g : start + period;
      const end = min(start + period, max(start, safe));
      let now = start;
      for (let d = start; d < end;) {
        const f = (d * A / p) * F / B, next = jump(d, p, A, B, F, end);
        const gap = Rr * d - Ll * f;
        if (gap > 0n) {
          const slope = Ll - Rr;
          const passAt = slope > 0n ? d + (gap + slope - 1n) / slope : next;
          now = min(passAt, next);
          if (now >= best) return;
        }
        d = next;
      }
      if (now < best) best = now;
    }
    function subtract(d, k, startAt) {
      const out = d.slice();
      for (let i = startAt; i < out.length && k; i++) {
        const t = min(k, out[i]);
        out[i] -= t;
        k -= t;
      }
      if (k) throw Error('invalid removal count');
      return out;
    }
    for (let m = copies; m <= count && m < a && best > start; m++) {
      const A = a - m, xs = ds.map(d => d * A / a), left = subtract(mult, m, 0);
      candidate(a, A, 1n, 1n, xs, left);
      if (best === start) break;
      for (let i = 1; i < ds.length && best > start; i++) {
        const B = xs[i], pool = left.slice(i).reduce((u, v) => u + v, 0n);
        if (left[i] === 0n) continue;
        for (let k = 1n; k <= pool && k < B && best > start; k++) {
          const F = B - k;
          candidate(a, A, B, F, xs.map(x => x * F / B), subtract(left, k, i));
        }
      }
    }
    if (finiteHeads) {
      for (let pivot = 1; pivot < ds.length && best > start; pivot++) {
        const p = ds[pivot], avail = mult.slice(pivot).reduce((x, y) => x + y, 0n);
        for (let m = 1n; m <= avail && m < p && best > start; m++) {
          const A = p - m, xs = ds.map(d => d * A / p), left = subtract(mult, m, pivot);
          candidate(p, A, 1n, 1n, xs, left);
          for (let z = 0; z < ds.length && best > start; z++) {
            if (!left[z]) continue;
            const B = xs[z], pool = left.slice(z).reduce((x, y) => x + y, 0n);
            for (let k = 1n; k <= pool && k < B && best > start; k++) {
              const F = B - k;
              candidate(p, A, B, F, xs.map(x => x * F / B), subtract(left, k, z));
            }
          }
        }
      }
    }
    return best;
  }

  const pairUpper = stagedPairs ? stagedPairUpper : singlePairUpper;
  function stagedPairUpper(ds, mult, R, den, limit) {
    const a = ds[0], start = max(ds.at(-1) + 1n, den / R + 1n);
    if (limit <= start) return limit;
    const plans = new Map();
    function release(counts, j, n) {
      const ret = counts.slice();
      for (let i = j; i < counts.length && n > 0n; i++) {
        const h = min(ret[i], n);
        ret[i] -= h;
        n -= h;
      }
      if (n) throw Error('reserve count');
      return ret;
    }
    function candidate(p, A, B, F, ds, counts) {
      let L = C, ld = Q;
      for (let i = 0; i < ds.length; i++)
        if (counts[i]) {
          if (ds[i] <= 0n) return;
          L = L * ds[i] - counts[i] * ld;
          ld *= ds[i];
          const g = gcd(L < 0n ? -L : L, ld);
          L /= g;
          ld /= g;
        }
      if (L <= 0n) return;
      const U = L * den, V = R * ld, g = U * A * F - V * p * B;
      if (g <= 0n) return;
      const err = F * (p - gcd(p, A)) + p * (B - gcd(B, F)), safe = (U * err + g - 1n) / g;
      if (safe > start + 3n * a) return;
      let cut = start;
      for (let d = start; d < safe;) {
        const f = (d * A / p) * F / B, next = jump(d, p, A, B, F, safe), gap = V * d - U * f;
        if (gap > 0n) cut = min(next, d + (gap + U - V - 1n) / (U - V));
        d = next;
      }
      if (cut < limit) limit = cut;
      const key = [p, A, B, F, L, ld].join(',');
      plans.set(key, {p, A, B, F, L, ld, cut});
    }
    for (let q = 0; q < ds.length && limit > start; q++) {
      const p = ds[q], count = mult.slice(q).reduce((a, b) => a + b, 0n);
      for (let m = 1n; m <= count && m < p && limit > start; m++) {
        const A = p - m, xs = ds.map(d => d * A / p), left = release(mult, q, m);
        candidate(p, A, 1n, 1n, xs, left);
        for (let z = 0; z < ds.length && limit > start; z++) {
          if (!left[z]) continue;
          const B = xs[z], pool = left.slice(z).reduce((u, v) => u + v, 0n);
          for (let k = 1n; k <= pool && k < B && limit > start; k++) {
            const F = B - k;
            candidate(p, A, B, F, xs.map(x => x * F / B), release(left, z, k));
          }
        }
      }
    }
    if (limit === start) return limit;
    const top = [...plans.values()]
                    .sort(
                        (a, b) => a.cut < b.cut ? -1 :
                            a.cut > b.cut       ? 1 :
                                                  0)
                    .slice(0, 14);
    for (let i = 0; i < top.length; i++)
      for (let j = i + 1; j < top.length; j++) {
        const p = top[i], q = top[j], upper = max(p.cut, q.cut);
        let loN = 0n, loD = 1n, hiN = 1n, hiD = 1n, d = upper - 1n;
        for (; d >= start; d--) {
          const f1 = (d * p.A / p.p) * p.F / p.B, f2 = (d * q.A / q.p) * q.F / q.B;
          if (!f1 || !f2) break;
          const u1 = p.L * f1, u2 = q.L * f2, X = R * d * p.ld * u2, Y = R * d * q.ld * u1,
                Z = den * u1 * u2;
          const step = X - Y, cap = Z - Y;
          if (step === 0n) {
            if (cap < 0n) break;
            continue;
          }
          if (step > 0n) {
            if (cap * hiD < hiN * step) {
              hiN = cap;
              hiD = step;
            }
          } else if ((-cap) * loD > loN * (-step)) {
            loN = -cap;
            loD = -step;
          }
          if (loN * hiD > hiN * loD) break;
        }
        if (d + 1n < limit) limit = d + 1n;
        if (limit === start) return limit;
      }
    return limit;
  }
  function singlePairUpper(ds, mult, R, den, limit) {
    const a = ds[0], start = max(ds.at(-1) + 1n, den / R + 1n),
          count = mult.reduce((x, y) => x + y, 0n);
    if (limit <= start) return limit;
    const plans = [];
    for (let m = 1n; m <= count && m < a; m++) {
      const A = a - m, vs = ds.map(d => d * A / a);
      let left = m, L = C, ld = Q, valid = true;
      for (let i = 0; i < vs.length; i++) {
        const used = min(left, mult[i]);
        left -= used;
        const n = mult[i] - used;
        if (!n) continue;
        if (!vs[i]) {
          valid = false;
          break;
        }
        L = L * vs[i] - n * ld;
        ld *= vs[i];
        const g = gcd(L < 0n ? -L : L, ld);
        L /= g;
        ld /= g;
      }
      if (!valid || L <= 0n) continue;
      const U = L * den, V = R * ld, g = U * A - V * a;
      if (g <= 0n) continue;
      const err = a - gcd(a, A), safe = (U * err + g - 1n) / g;
      if (safe > start + copies * a) continue;
      let cut = start;
      for (let d = start; d < safe;) {
        const f = d * A / a, next = jump(d, a, A, 1n, 1n, safe), gap = V * d - U * f;
        if (gap > 0n) cut = min(next, d + (gap + U - V - 1n) / (U - V));
        d = next;
      }
      if (cut < limit) limit = cut;
      plans.push({A, L, ld, cut});
    }
    if (limit === start) return limit;
    plans.sort((a, b) => a.cut < b.cut ? -1 : a.cut > b.cut ? 1 : 0);
    const top = plans.slice(0, 8);
    for (let i = 0; i < top.length; i++)
      for (let j = i + 1; j < top.length; j++) {
        const p = top[i], q = top[j], upper = max(p.cut, q.cut);
        let loN = 0n, loD = 1n, hiN = 1n, hiD = 1n, d = upper - 1n;
        for (; d >= start; d--) {
          const f1 = d * p.A / a, f2 = d * q.A / a;
          if (!f1 || !f2) break;
          const u1 = p.L * f1, u2 = q.L * f2, X = R * d * p.ld * u2, Y = R * d * q.ld * u1,
                Z = den * u1 * u2;
          const step = X - Y, cap = Z - Y;
          if (step === 0n) {
            if (cap < 0n) break;
            continue;
          }
          if (step > 0n) {
            if (cap * hiD < hiN * step) {
              hiN = cap;
              hiD = step;
            }
          } else if ((-cap) * loD > loN * (-step)) {
            loN = -cap;
            loD = -step;
          }
          if (loN * hiD > hiN * loD) break;
        }
        if (d + 1n < limit) limit = d + 1n;
        if (limit === start) return limit;
      }
    return limit;
  }


  function verifyPaired(rows) {
    const total = {
      rows: 0,
      two: 0,
      initial: 0,
      three: 0,
      afterThree: 0,
      four: 0,
      afterFour: 0,
      deep: 0,
      left: 0
    };
    for (const a of rows) {
      const f = flexibleTwoDeadlines(twoDeadlines(a, a).missed);
      const patched = new Map(f.missed.map(([aa, bb, tt]) => {
        const x = BigInt(aa), b = BigInt(bb), t = BigInt(tt), [start, D] = upper(x, b, t),
              R = C * x * b - Q * (copies * b + t * x), den = Q * x * b;
        const cut = Number(pairUpper([x, b], [copies, t], R, den, BigInt(D)));
        total.initial += cut - start;
        return [[aa, bb, tt].join(','), cut];
      }));
      const g = threeDeadlines(f.missed, true, patched), h = fourDeadlines(g.failed),
            l = remainingTails(h.failed);
      const row = {
        a,
        two: f.missed.length,
        three: g.counts.cases,
        afterThree: g.failed.length,
        four: h.counts.cases,
        afterFour: h.failed.length,
        deep: l.stats.nodes,
        left: l.leftovers.length
      };
      total.rows++;
      for (const k of Object.keys(row))
        if (k !== 'a') total[k] += row[k];
      if (row.left) throw Error('unclosed row ' + JSON.stringify(row));
    }
    return total;
  }

  function highMinimum(lo) {
    const {missed} = flexibleTwoDeadlines(twoDeadlines(lo, 150).missed);
    const out = [];
    for (const [aa, bb, tt] of missed) {
      const a = BigInt(aa), b = BigInt(bb), t = BigInt(tt),
            R = C * a * b - Q * (copies * b + t * a), den = Q * a * b, A = a - copies,
            B = b * A / a, L = C * B - Q * t, ld = Q * B;
      if (copies + t > a || R <= 0n || L <= 0n) throw Error('invalid head');
      const gap = L * den * A - R * ld * a;
      if (gap <= 0n) throw Error('no linear upper bound');
      const q = L * den * (a - gcd(a, A)), safe = (q + gap - 1n) / gap,
            D0 = max(b + 1n, den / R + 1n);
      const D = lastFailure(D0, safe, a, A, L * den, R * ld);
      if (D > D0) out.push([aa, bb, tt, Number(D0), Number(D - 1n)]);
    }
    return {
      input: missed.length,
      remaining: out.length,
      maxThird: Math.max(...out.map(r => r.at(-1))),
      maxRelative: Math.max(...out.map(r => r.at(-1) - r[0])),
      maxGap: Math.max(...out.map(r => r[1] - r[0])),
      maxT: Math.max(...out.map(r => r[2]))
    };
  }
  return {
    twoDeadlines,
    flexibleTwoDeadlines,
    threeDeadlines,
    fourDeadlines,
    remainingTails,
    highMinimum,
    verifyPaired
  };
}

module.exports.dailySearch = copies => createSearch(copies, 'daily');

module.exports.fiveCopyBatch = function(first, last, {groupPrefixes}) {
  const search = createSearch(5n, groupPrefixes ? 'grouped' : 'tails');
  const rows = [];
  for (let a = first; a <= last; a++) {
    const pairs = search.twoDeadlines(a, a);
    const f = search.flexibleTwoDeadlines(pairs.missed);
    const g = search.threeDeadlines(f.missed, true);
    const h = search.fourDeadlines(g.failed);
    const l = search.remainingTails(h.failed);
    if (l.leftovers.length) throw Error('unclosed row ' + a);
    rows.push({
      a,
      two: f.missed.length,
      threeCases: g.counts.cases,
      three: g.failed.length,
      fourCases: h.counts.cases,
      four: h.failed.length,
      deeperNodes: l.stats.nodes,
      left: l.leftovers.length
    });
  }
  return {rows, high: search.highMinimum(last + 1)};
};
