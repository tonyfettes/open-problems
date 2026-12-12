"""Reconstruct inherited single-three witnesses and check every reachable prefix at eleven visits."""
from collections import Counter
from fractions import Fraction
from math import ceil

from verify_k_visits_12_three import inherited as inherited_twelve
from verify_k_visits_30 import classify, density, require

CAP = Fraction(37, 42)
PREVIOUS = Fraction(7, 8)
QUOTA = 11


def inherited(core, record):
    kind = record["type"]
    if kind in ("split", "word"):
        return record
    if kind == "finite":
        spare = CAP - density(core)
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


def check_single_three(base13, delta12, corrections):
    def decode(data):
        return {tuple(map(int, key.split(","))): record for key, record in data.items()}

    raw13 = decode(base13)
    prev12 = decode(delta12)

    def get_twelve(core):
        if core in prev12:
            return prev12[core]
        return inherited_twelve(core, raw13[core])

    class Records(dict):
        def __missing__(self, core):
            record = inherited(core, get_twelve(core))
            self[core] = record
            return record

    records = Records(decode(corrections))
    return classify(records, cap=CAP, quota=QUOTA, bounds={1: PREVIOUS, 4: CAP, 5: CAP})
