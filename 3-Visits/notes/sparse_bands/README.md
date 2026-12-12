# Sparse secondary populations

[3-Visits overview](../../README.md)

Start with calendar reservations, then choose a construction according to the secondary deadlines. The [single-band table](../single_band/README.md) compares the hypotheses on counts and scales.

## Reproduction

Run from `3-Visits/`.

```sh
python3 -B scripts/calendars/check_sparse_slow_pair.py
python3 -B scripts/calendars/check_sparse_half_secondary.py
```

These check slow-pair calendars and sample half-period calendars with secondary tasks.

## Reading order

- [Reserving a sparse set of tasks with logarithmic window error](sparse_calendar_reservations.md)
- [A sparse pair of slow bands at three halves and three times the ordinary deadline](sparse_slow_pair.md) · [`check_sparse_slow_pair.py`](../../scripts/calendars/check_sparse_slow_pair.py)
- [A sparse half-period group absorbs a smaller arbitrary list](sparse_half_secondary.md) · [`check_sparse_half_secondary.py`](../../scripts/calendars/check_sparse_half_secondary.py)
- [Closing the sparse outer pair at ratios two thirds and two](sparse_outer_secondary.md)

## Further notes

- [A sparse fast majority with arbitrary secondary deadlines](fast_majority_secondary.md)
- [Arbitrary additional tasks with two sparse outer bands](mixed_outer_secondary.md)
- [Arbitrary secondary deadlines at an imbalanced pair of sparse bands](secondary_outer_profile.md)
- [A sparse slow majority with arbitrary secondary deadlines](slow_majority_secondary.md)
- [Additional deadlines above three halves of the main period](slow_outer_secondary_chains.md)
- [A sparse fast majority near two thirds of one ordinary period](sparse_fast_dominant.md)
- [An explicit finite bound for a few deviations from integer harmonics](sparse_harmonic_pumping.md) · [`check_sparse_harmonic_pumping.py`](../../scripts/calendars/check_sparse_harmonic_pumping.py)
- [Sparse deadlines near two thirds and twice the ordinary period](sparse_outer_tiers.md)
- [A sparse band at three halves of the ordinary period](sparse_three_halves.md)
