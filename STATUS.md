# Formalization status

All five modules build with Lean 4.19.0 and its bundled libraries. They use no unfinished proofs, native evaluation or added axioms. The build prints axiom dependencies for the main results. They report at most `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean.

## Equality.lean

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

## Further Lean results

* [Realize.lean](Realize.lean) proves `realize` and `realize_bank` for arbitrary nonconstant outputs. The construction takes the disjunction of all subcubes forcing true. Nonconstancy ensures a nonempty disjunction and at least one literal per term. `fixed_base`, `some_base` and `bank_base` remove the feasibility hypotheses above.
* [Minima.lean](Minima.lean) proves `fixed_minima` and `bank_minima` with attained least costs and the derivative lower bound. The bank result assumes free NOT.
* [Signs.lean](Signs.lean) identifies the two possible patterns on essential inputs for a qualifying function. [Count.lean](Count.lean) gives a duplicate-free list of all tight bases of length 2^(n−e+1) for e essential inputs. This assumes unateness when NOT is free and monotonicity otherwise. By `some_base` there are no tight bases in the remaining nonconstant cases. For free NOT, `bank_equations` proves the parity test at a specified base given a valid orientation per output.

## Outside Lean

The paper's verification section describes the original file. The prime-implicant optimization in Section 2, the interpretation of semantic prefixes as conventional circuits, the whole-program interval interpretation of the local endpoint identities, the explicit gate-loss count, the linear-time graph algorithm and NP-completeness are outside the formal statements. Lean checks the cost identity behind the reduction from Max-Cut. The numerical checks use Python.

Author dIHlHIb. The work used AI extensively and has had no human review. See the [README](README.md) for review scope.
