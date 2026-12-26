# When is the hazard derivative bound tight?

GitHub user dIHlHIb · [Research note](paper.pdf) · [TeX source](paper.tex) · [Formalization status](STATUS.md)

## Prior work and question

[Ikenmeyer et al., Theorem 4.9](https://doi.org/10.1145/3320123) turn a hazard-free circuit into a monotone circuit for any fixed-base hazard derivative. [London Arazi and Shpilka, Theorem 31 and Question 51](https://doi.org/10.4230/LIPIcs.ICALP.2025.115) characterize equality for formulas and ask about circuits. The question, word for word (Question 51, repeated as Question 7.2 of the full version):

> Let f : {0,1}ⁿ → {0,1} be a non-constant Boolean function. Is it true that there exists x ∈ {0,1}ⁿ such that: size⁺_C(df(x;·)) = size^𝔲_C(f), if and only if f is a unate function?

Here size⁺_C is minimum monotone circuit size and size^𝔲_C is minimum hazard-free circuit size. The [full version, §§2 and 7](https://arxiv.org/pdf/2411.09026v3) counts leaves for formulas and vertices plus edges for circuits.

**With NOT gates paid for, as in that definition, the answer is no.** The unate function NOT z costs 3. Its derivative at either base is a projection costing 1. If NOT gates are free instead, the answer is yes, but that is a different size convention from the paper's.

**This is a short technical note and its contribution is thin.** The answer to the question as stated is a one-inverter observation. The positive-price existence result follows immediately from the earlier transformation, which removes every NOT, and the known monotone case.

What the note adds is modest. It tracks equality at each base through a shared circuit. It also treats free internal inversions and several designated outputs. [Jukna](https://doi.org/10.1137/20M1355240) gives a related simplification with negations confined to inputs. [McGeer, §5.3](https://digicoll.lib.berkeley.edu/record/137524/files/ERL-89-137.pdf) describes the opposite starting points in terms of monotone walks. The graph tests use classical signed graph balance and Simple Max Cut. A limited literature search found no earlier statement of the full result, which does not establish priority.

## What the test says

For a nonconstant Boolean function, a mask frees some bits of a base assignment. The derivative reports whether the output varies over the resulting subcube. A base is tight if the minimum AND/OR cost of the derivative equals the minimum hazard-free cost of the function. Monotone means nondecreasing in every input. Unate means monotone after complementing a subset of inputs. The model has no constants, unrestricted reuse, a common positive price for two-input AND and OR, and nonnegative integer source and NOT prices.

| NOT price | When some base is tight | Tight base bits on essential inputs |
|---|---|---|
| Positive | The function is monotone | All zero or all one |
| Zero | The function is unate | The minimizing orientation or its opposite |

Unused coordinates can be set arbitrarily. For either qualifying case Lean proves that a function on n inputs with e essential coordinates has exactly 2^(n−e+1) distinct tight bases. It constructs hazard-free realizations and proves the criteria for attained least costs, including the shared free-inversion case. With free inversion one base must work for every output of a bank. After ruling out any output that fails unateness and finding the signs of the essential variables, this is a linear-time parity test. For banks consisting of one `z_i AND NOT z_j` per oriented edge of a simple graph, with free sources and NOT and unit binary gates, the best joint derivative bound equals the maximum cut size. Lean checks this cost identity. The resulting NP-completeness statement is on paper only and relies on the known hardness of Simple Max Cut.

## Use and limits

For a small truth table, inspect the edges in each input direction. If an input can both increase and decrease the output, no single derivative can be tight. Otherwise discard the irrelevant inputs. With free NOT choose zero for increasing inputs and one for decreasing inputs, or reverse every choice. With paid NOT a decreasing input rules out a tie. For example, `a AND NOT b` has free-model tight bases 01 and 10 and no paid-model tight base.

This can tell a designer when a monotone lower bound can certify the abstract optimum. It gives neither that numerical optimum in general nor a test of a particular implementation's timing, glitches or physical area. A full truth table already has exponential size in the number of inputs. The Max-Cut result concerns the specified joint objective. Depth, restricted fan-out, other gate libraries and optimizing the single-output bound remain outside the claim.

## Reproduce the finite checks

Run `python3 -B check.py` with Python 3.10 or later and assertions enabled. The standard-library script prints the counts in [expected.txt](expected.txt). Single-output tests cover every nonconstant function and base on one through three bits. The two-input shared test covers all nonempty sets of nonconstant outputs. The graph check uses index orientations on two through five vertices.

With Lean 4.19.0 on the path, `sh reproduce.sh` also compares the counts with the reference file, builds all five modules, prints the axiom dependencies of the main results and fails on any unfinished proof. Run `sh check-lean.sh` for Lean alone. See [STATUS.md](STATUS.md) and the [build guide](lean/README.md) for the current scope. No Lean dependency is required to reproduce the numbers.

## Authorship and review

Proofs, programs and text were produced with heavy use of AI systems. For the original version, independent AI reviews re-derived the proofs, repeated the finite checks with separate programs and rebuilt Equality.lean. The additional proofs and documentation are AI-assisted. An independent AI reader compared the added Lean statements with the text. No human expert or journal has reviewed this work.

[LICENSE](LICENSE) covers the code under MIT and the text and tables under CC BY 4.0. Citation metadata is in [CITATION.cff](CITATION.cff).
