# Checking hazard derivative equality

From the package root run `sh check-lean.sh` with Lean 4.19.0 on PATH. It builds the five root-level modules sequentially in a temporary directory. No external Lean package is needed. Run `sh reproduce.sh` to include the Python comparison. The build prints the axiom dependencies, which are subsets of `propext`, `Classical.choice` and `Quot.sound`.

Start with Equality.lean for the cost model. Realize.lean supplies realizability. Signs.lean and Count.lean derive the coordinate conditions, count and bank parity equations. Minima.lean proves the least-cost formulations. See [STATUS.md](../STATUS.md) for hypotheses and remaining paper results.

Author dIHlHIb. AI-assisted work without human review.
