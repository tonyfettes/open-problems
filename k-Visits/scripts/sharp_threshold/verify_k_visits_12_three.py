"""Reconstruct inherited single-three witnesses and check every reachable prefix."""
from collections import Counter
from fractions import Fraction
from math import ceil

from verify_k_visits_15 import prefixes
from verify_k_visits_30 import classify, density, require

CAP = Fraction(7, 8)
PREVIOUS = Fraction(131, 150)
QUOTA = 12


def inherited(core, record, *, cap=CAP, quota=QUOTA):
    kind = record["type"]
    if kind in ("split", "word"):
        return record
    if kind == "finite":
        spare = cap - density(core)
        # Extra labels receive deadlines ceil(j/spare). Retain as many
        # as needed before consecutive blocks can serve all later labels.
        require(spare * quota < 1, "inherited core needs an explicit witness")
        padding = []
        while spare and (len(core) + len(padding)) * quota + 1 > ceil((len(padding) + 1) / spare):
            padding.append(ceil((len(padding) + 1) / spare))
        n = len(core) + len(padding)
    else:
        require(kind == "finite_stream", "unexpected inherited witness")
        n = len(core)
    counts = Counter()
    retained = []
    for ch in record["word"]:
        if ch != "*" and ord(ch) - ord("A") < n and counts[ch] < quota:
            retained.append(ch)
            counts[ch] += 1
        elif kind == "finite_stream":
            retained.append("*")
    word = "".join(retained).rstrip("*")
    if kind == "finite":
        return {"type": kind, "word": word, "padding": padding}
    return {"type": kind, "word": word}


def corrected_records(previous, corrections, *, cap, quota):
    """Keep explicit corrections visible to the reachability audit.

    Only materialize inherited records reached by the current traversal.
    Each layer truncates its predecessor at its own quota and density cap.
    """
    class Records(dict):
        def __missing__(self, core):
            record = inherited(core, previous[core], cap=cap, quota=quota)
            self[core] = record
            return record

    return Records(prefixes(corrections))


def twelve_records(base, corrections):
    return corrected_records(prefixes(base), corrections, cap=CAP, quota=QUOTA)


def check_single_three(base, corrections):
    records = twelve_records(base, corrections)
    return classify(records, cap=CAP, quota=QUOTA, bounds={1: PREVIOUS, 4: CAP, 5: CAP})
