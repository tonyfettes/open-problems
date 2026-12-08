"""Reconstruct inherited single-three witnesses and check every reachable prefix."""
from collections import Counter
from fractions import Fraction
from math import ceil

from verify_k_visits_30 import classify, density, require

CAP = Fraction(7, 8)
PREVIOUS = Fraction(131, 150)
QUOTA = 12


def inherited(core, record):
    kind = record["type"]
    if kind in ("split", "word"):
        return record
    if kind == "finite":
        spare = CAP - density(core)
        # Extra labels receive deadlines ceil(j/spare). Retain as many
        # as needed before consecutive blocks can serve all later labels.
        require(spare * QUOTA < 1, "inherited core needs an explicit witness")
        padding = []
        while spare and (len(core) + len(padding)) * QUOTA + 1 > ceil((len(padding) + 1) / spare):
            padding.append(ceil((len(padding) + 1) / spare))
        n = len(core) + len(padding)
    else:
        require(kind == "finite_stream", "unexpected inherited witness")
        n = len(core)
    counts = Counter()
    retained = []
    for ch in record["word"]:
        if ch != "*" and ord(ch) - ord("A") < n and counts[ch] < QUOTA:
            retained.append(ch)
            counts[ch] += 1
        elif kind == "finite_stream":
            retained.append("*")
    word = "".join(retained).rstrip("*")
    if kind == "finite":
        return {"type": kind, "word": word, "padding": padding}
    return {"type": kind, "word": word}


def check_single_three(base, corrections):
    def decode(data):
        return {tuple(map(int, key.split(","))): record for key, record in data.items()}

    class Records(dict):
        def __missing__(self, core):
            record = inherited(core, previous[core])
            self[core] = record
            return record

    previous = decode(base)
    records = Records(decode(corrections))
    return classify(records, cap=CAP, quota=QUOTA, bounds={1: PREVIOUS, 4: CAP, 5: CAP})
