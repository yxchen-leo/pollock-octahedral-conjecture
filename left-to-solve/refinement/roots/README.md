# One uniform ternary prefix in the Pollock grid

This directory proves the last step of the [uniform-substitution reduction](../README.md). The new statement specifies how the choice of one of three roots can depend on its digits. It leads back to the same two catalogue statements as the [direct proof](../../GridToResidual.lean).

## What the three steps prove

| Lean source | Claim |
| --- | --- |
| [Reduction](reductions/oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.lean) | The next three steps imply H4 of the preceding reduction. This includes transport of the local test by multiplication by a unit square at 3. |
| [H1](proofs/oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H1.lean) | For every normalized scale and every pair of modular inputs, construct three roots modulo $3^{19}$ with distinct residues $0,1,2$ modulo 3. Prove the congruences for their sum and for the sum of their pairwise products. |
| [H2](proofs/oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H2.lean) | Recover the original congruence modulo $3^{1+b+j}$ from a single root and the local tests, for $b \le 13$ and $j \le 5$. |
| [H3 and both catalogue statements](Roots.lean) | Read the selected root from a successful path in the grid. Show that one prefix works for all its lifts. Compose the steps through the two earlier reductions and the catalogue targets. |

Fix a cell input $y,z$, the residues $s,x,e$ at 5 and a square residue $D$ at 2 as in H3. Write $A_0,B_0,C_0$ for the six least significant ternary digits of the roots, viewed as integers in $[0,729)$ with respective residues $0,1,2$ modulo 3. H3 has the following quantifier order.

1. Take **any** such triple. The sum divided by 3 and the pairwise products determine the required lower-precision data.
2. Choose **one** of the three prefixes $L$.
3. For **every** $R<3^{19}$ with $R\equiv L\pmod{729}$, produce the witnesses in H3. These witnesses may depend on $R$.

The choice of $L$ therefore precedes the last thirteen digits of the selected root. In `PollockBranches.prefix_choice`, if each prefix admitted a bad lift, the three bad lifts would give a triple for which no path succeeded. The proof in `PollockRoot.lift` rules out this triple by tracking which root the checked grid selects. It works for arbitrary extensions of the other two prefixes as well.

The reduction exposes $3^{15}$ triples of prefixes and $3^{13}$ possible lifts per selected prefix. The replay uses the existing 15,104 tiles. These counts describe the quantifiers and do not measure a new certificate size. The reduction and H1 and H2 have individual single-file sources. H3 still uses the multi-module grid. Inclusion here makes no claim about platform acceptance.

## Reproduction

Use the [parent environment](../../README.md#reproduction) and run the desired command from the repository root.

```sh
python -B left-to-solve/refinement/roots/replay_roots.py --fetch --sources-only
python -B left-to-solve/refinement/roots/replay_roots.py --fetch --steps-only
python -B left-to-solve/refinement/roots/replay_roots.py --fetch --full --jobs 4
```

- `--sources-only` checks the upstream pins, the earlier assemblies and [these source digests](inputs.json). It checks that the assembled proof uses the two independent proof bodies with `OMA.solution` renamed to `PollockRoot.one` and `PollockRoot.two`, as well as the previous three proof bodies.
- `--steps-only` builds the required reductions, then checks this reduction and its H1 and H2 proofs with the OMA guard and an axiom audit.
- `--full` also rebuilds the grid and checks H3, both preceding residual steps, the original covering assertion and both catalogue statements. A successful run ends with `PASS one uniform prefix, both residual steps, H3 and both catalogue statements`.

For offline input, replace `--fetch` with `--oma PATH` pointing to a tree containing the eight [pinned upstream files](../../inputs.json). The dependency and cache options match the [direct route](../../README.md#reproduction).

Chen Yanxi (`yxchen-leo`) prepared this refinement with OpenAI Codex (`gpt-6.3-astra`). The [original attributions](../../README.md#attribution) also apply.
