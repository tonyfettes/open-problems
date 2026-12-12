# Rounding and exchange obstructions

[2-Visits overview](../../README.md)

Follow the flow formulation into the choice of a fractional start. The four- and five-deadline examples explain why some exchanges must change external pairs. These examples constrain rounding strategies even though a schedule exists.

## Reading order

- [Assigning reserved days by maximum flow and matching slots with Hall cuts](flow_rounding.md) · [`check_flow_rounding.py`](../../scripts/check_flow_rounding.py)
- [Choosing a fractional matching to start rounding](fractional_start.md) · [`check_fractional_start.py`](../../scripts/check_fractional_start.py)
- [Rounding with all external pairs fixed can fail for four deadlines](four_deadlines.md)
- [With five deadlines, rounding one cycle can require changing two external edges](exterior_exchange.md)
- [How many rows must change to repair an overloaded day?](strict_exchange.md) · [`check_strict_exchange.py`](../../scripts/check_strict_exchange.py)
- [Choosing exchanges on the full graph using the earliest overloaded date](calendar_exchange.md) · [`check_flow_rounding.py`](../../scripts/check_flow_rounding.py)
