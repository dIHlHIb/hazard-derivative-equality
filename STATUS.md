# Formalization status

[Equality.lean](Equality.lean) targets Lean 4.19.0 with Std. It builds without errors. It contains no `sorry`, no `native_decide` and no axiom of its own. The file ends with axiom queries for the main results. They report at most `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean.

## In the file

The model uses any finite number of input bits. A finite instruction sequence extends a set of available signals. A source list costs its length times the input price. Instructions are charged even if they duplicate an available signal. AND and OR have a common positive price. Sources and NOT have nonnegative prices. There are no constant gates. Fan-out and output selection are free.

A wire records a Boolean value function and an uncertainty bit for each base and mask. Hazard freedom requires the correct value function and exact uncertainty at every base and mask. The derivative uses existence of a completion with a different value. Tightness compares feasibility at **every** natural-number budget. For realizable targets, feasible budgets form a nonempty upper interval, so this compares the two minima.

| Statements | Scope |
|---|---|
| `kleene`, `kleene_inv` | Local endpoint identities for binary gates and NOT |
| `translate`, `lower`, `joint_lower` | A shared translation with no increase in cost, and the resulting lower bounds |
| `tight_iff`, `free_iff` | The fixed-base identity in Theorem 1 and the free-inversion monotonicity test |
| `free_answer`, `paid_answer` | Existence of a tight base for nonconstant functions in Corollary 2 |
| `literal_cost`, `derivative_cost`, `counterexample` | Exact graph-price thresholds 3 and 1 and the unate counterexample |
| `joint_free` | Theorem 3 for a finite list with a common base and zero unary price |
| `edge_table` | The derivative table for one edge output in Section 5 |
| `bank_cost`, `bank_derivative` | Both minima of Theorem 4, for every finite simple graph with any orientation, at every budget |
| `bank_maxcut` | Some base has joint derivative cost at least K exactly when some cut has at least K edges |
| `bank_tight` | Joint equality at a base exactly when every edge crosses the cut |
| `triangle_example` | A simple graph satisfying the hypothesis, with largest cut 2 |
| `projection_example` | A nonconstant feasible example at every allowed price schedule |

The fixed-base and existence equivalences take a witness of hazard-free feasibility at some budget. The joint equivalence takes one witness for the whole list. The edge output theorems need no such witness. They assume only that the edge list has no loops and no edge listed twice in either direction. The feasibility assumptions do not give an optimal circuit or assume equality.

## On paper

Section 2 supplies general realizability using prime implicants. Combining finitely many programs gives a joint witness. The interpretation of semantic prefixes as ordinary circuits and of local endpoint identities as whole-program interval evaluation uses induction outside the file. The explicit gate-loss count, essential-coordinate descriptions and base count, signed graph algorithm, and numerical tests are outside the formal statements. The NP-completeness statement is also on paper only. Lean checks the cost identity behind the reduction from Max-Cut. It does not formalize running time, membership in NP or the known hardness of Simple Max Cut.

The [paper](paper.pdf) and [README](README.md) describe the costs, limits and review status.
