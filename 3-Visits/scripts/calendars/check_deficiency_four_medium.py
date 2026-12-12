"""Verify medium-width deficiency-four cores using the sorted finite box cover."""

from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
from subprocess import PIPE, Popen

from check_deficiency_four_large_k import WORDS
from check_deficiency_four_small import check_size
from check_exceptional_words import calendar, edges
from verify_theorems import verify_schedule


@lru_cache(maxsize=None)
def calendar_edges(d, word, k):
    holes = 4 + len(word)//3-k
    graph = []
    for u, v, coeff in edges(holes, word, k):
        label = next((i for i, x in enumerate(coeff[1:-1]) if x), k)
        graph.append((u, v, coeff[0]*d+coeff[-1], label))
    return holes, graph


def catalogue_candidate(d, extra):
    k = len(extra)
    limits = (*extra, 0)
    for word in WORDS.get(k, ()):
        holes, edges_list = calendar_edges(d, word, k)
        positions = [0]*(holes+1)
        graph = [(u, v, base+limits[i]) for u, v, base, i in edges_list]
        for _ in positions:
            changed = False
            for u, v, bound in graph:
                if positions[v] > positions[u]+bound:
                    positions[v] = positions[u]+bound
                    changed = True
            if not changed:
                # Recover all dates with the existing independent implementation.
                calendar(d, 4, extra, [word])
                return True
    return False


def lifted_candidates(helper):
    """Try expanding a small calendar to D and replay the full resulting word."""

    @lru_cache(maxsize=12000)
    def small_word(deadlines):
        helper.stdin.write(" ".join(map(str, deadlines)) + "\n")
        helper.stdin.flush()
        answer = helper.stdout.readline()
        if not answer:
            raise RuntimeError("word generator exited before replying")
        if not answer.strip():
            return None
        word = tuple(map(int, answer.split()))
        verify_schedule(3, deadlines, word)
        return word

    def candidate(d, extra):
        if d < 20:
            return False
        target = sorted([d]*(d-4)+list(extra))
        for h in (10, 13, 16):
            for adjustment in (0, h//2, h-1):
                # The choice of small deadlines proposes a word; the full
                # replay below checks the integer rounding, phases and tail.
                coarse = sorted([h]*(h-4)+[max(1, (e*h+d*adjustment//h)//d) for e in extra])
                word = small_word(tuple(coarse))
                if word is None:
                    continue
                for phase in range(h):
                    columns = [(c*d+phase)//h for c in range(1, h+1)]
                    last = [0]*len(coarse)
                    needed = [0]*len(coarse)
                    events = []
                    for index, label in enumerate(word):
                        row, col = divmod(index, h)
                        day = row*d+columns[col] if row < 3 else 3*d+index-3*h+1
                        needed[label] = max(needed[label], day-last[label])
                        last[label] = day
                        events.append((day, label))
                    needed.extend([d]*(d-h))
                    order = sorted(range(len(needed)), key=needed.__getitem__)
                    if any(needed[i] > e for i, e in zip(order, target)):
                        continue
                    unused = sorted(set(range(1, d+1))-set(columns))
                    for i, column in enumerate(unused, len(coarse)):
                        events.extend((row*d+column, i) for row in range(3))
                    labels = {i: rank for rank, i in enumerate(order)}
                    output = [labels[i] for _, i in sorted(events)]
                    verify_schedule(3, target, output)
                    return True
        return False

    return candidate


def check(first_d, last_d, first_k, last_k, helper):
    lift = lifted_candidates(helper) if helper else None

    def candidate(d, extra):
        return catalogue_candidate(d, extra) or (lift is not None and lift(d, extra))
    pairs = nodes = 0
    for d in range(first_d, last_d + 1):
        # (k-12)(D-12) <= 84 for every reduced nonempty core.
        counts = [check_size(d, k, helper, candidate)
                  for k in range(first_k, min(last_k, 12 + 84//(d-12)) + 1)]
        print(f"D={d}: {len(counts)} pairs, {sum(counts)} box nodes", flush=True)
        pairs += len(counts)
        nodes += sum(counts)
    print(f"Certified {pairs} pairs using {nodes} box nodes.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--min-d", type=int, default=13)
    parser.add_argument("--max-d", type=int, default=96)
    parser.add_argument("--min-k", type=int, default=7)
    parser.add_argument("--max-k", type=int, default=96)
    parser.add_argument("--word-helper", type=Path, help="compiled deficiency_four_words.cpp")
    args = parser.parse_args()
    if not (13 <= args.min_d <= args.max_d <= 96 and 7 <= args.min_k <= args.max_k):
        parser.error("require widths in [13, 96] and counts at least seven")
    helper = None
    if args.word_helper:
        helper = Popen([args.word_helper.resolve()], stdin=PIPE, stdout=PIPE, text=True)
    try:
        check(args.min_d, args.max_d, args.min_k, args.max_k, helper)
    finally:
        if helper:
            helper.stdin.close()
            if helper.wait() != 0:
                raise RuntimeError("word generator failed")
