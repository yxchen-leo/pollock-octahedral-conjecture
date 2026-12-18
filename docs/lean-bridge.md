# Where the Lean proofs end

The [final statements](../lean/Solution.lean) are in the namespace `Octahedral`. The three hypotheses are ordinary arguments to four theorems. The [axiom log](../verification/lean.log) audits the dependencies of each proof **including the proofs of the implications**. An implication with explicit arguments can have a clean axiom report even when its antecedents have to be supplied externally.

## The three inputs

| Name | Exact content | How it enters the manuscript |
| --- | --- | --- |
| [ShiftedFive](../lean/FiveTransfer.lean) | In the five-fold sum of $Q(0),\ldots,Q(7441)$, all bits in $[14169,2^{38})$ are set. Here $Q(i)=P(i+1)-1$. | Lemma 2.2. Two C computations test the inclusion. The logical equivalence with the unshifted condition `PositiveFive` is proved by `shift_five_iff`. |
| [JonesPall](../lean/RegularTransfer.lean) | For each of the 95 listed triples, representation of an integer by the diagonal form modulo every positive modulus implies representation by the form over the nonnegative integers. | Theorem 3.1. Nonnegative coordinates suffice because the variables are squared. Zero has a trivial representation. Positive real representability is automatic. The congruence formulation follows by compactness at each prime, and the converse by the Chinese remainder theorem. |
| [H3](../lean/OctahedralLarge.lean) | A finite assertion on the grid coordinates $y,z$ and residues $s,x,e$ in Lemma 4.1. It asks for the integer shift, three centres, both cubic inequalities, the congruence, a compatible regular form and the three all-lift conditions. | Sections 6 and 7, with external Python and C verification. Lemma 4.1 implies `H3` by choosing the minimum coefficient for `a` and permuting the three coefficients. The upper bound 240 is only needed by the verifier. |

No Lean theorem in this repository asserts any of these inputs on its own. In particular, the external programs do not generate a Lean proof term for every covered rectangle. The magnitude of the last finite search is one reason to distinguish a proof by exhaustive computation from a full formalization.

## What has been proved

The Lean project contains 69 proved theorems. The seven in `Solution.lean` are compared with a separate [specification](../lean/Challenge.lean).

| Declaration | Scope |
| --- | --- |
| `pollock_positive` | Seven positive indices for every $n\geq251$, given the three inputs. |
| `pollock` | Seven nonnegative indices for every natural number, given the three inputs. |
| `a131280` | Same implication with the polynomial written out and equality reversed. This is the mathematical target in the Left to Solve A131280 root. |
| `positive_exceptions` | The 85-element set comprises all positive exceptions for seven positive indices, given the three inputs. |
| `finite_checked` | **Unconditional.** Both versions through $101926714406744$, with positive indices starting at 251. |
| `obstructions` | **Unconditional.** Six terms with zero allowed fail at 17. Seven strictly positive terms fail at 250. |
| `exact_small_exceptions` | **Unconditional.** The set defined by bit tests has size 85 and is precisely the set of positive exceptions up to 250. |

The [base identities](../lean/OctahedralBase.lean) convert the diagonal representation to a sum using symmetric pairs. The [finite proof](../lean/OctahedralFinite.lean) proves the semantics of the bit recurrence, evaluates a five-sum interval through 8,388,607 by kernel computation and applies the gap bound twice. The [sharpness file](../lean/OctahedralSharp.lean) also checks the explicit sum at $2^{80}$.

The [precision proof](../lean/PrecisionLift.lean) lifts finite congruence data to every prime power. The [transfer proof](../lean/RegularTransfer.lean) handles the other primes, combines moduli, cancels the scale and derives `H2` from `JonesPall`. The large-range proof uses integer cubes, a power-of-two residue lift and directed rounding. [Pollock.lean](../lean/Pollock.lean) joins the ranges with hypotheses `PositiveFive`, `H2` and `H3`. [Solution.lean](../lean/Solution.lean) replaces the first two by the inputs in the first table.

## Replay and interpret the comparison

Use Lean 4.33.1, Git, Python 3.10 or later, and the exact package checkouts in [lake-manifest.json](../lean/lake-manifest.json). The Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. From the repository root with Elan and Lake available, prepare the dependencies and then run the verifier.

```sh
cd lean
lake exe cache get
cd ..
python -B scripts/check_lean.py
```

If the pinned dependencies are already built, they can be reused directly.

```sh
python -B scripts/check_lean.py --mathlib /path/to/packages/mathlib --packages /path/to/packages --lean-bin /path/to/toolchain/bin
```

The script verifies the installed revisions, compiles all eleven modules into a new temporary directory, reads the axiom report of [Audit.lean](../lean/Audit.lean), compares seven compiled propositions, then runs `leanchecker -v --fresh Audit`. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The small bit-vector computations use `decide +kernel`. No local file contains a proof placeholder.

[CheckTypes.lean](../scripts/CheckTypes.lean) loads separate environments for `Challenge` and `Solution`. It compares the expression defined by each proposition in `Challenge` with the type of its theorem in `Solution`. The two modules share definitions. The comparison checks exact agreement with the written specification, leaving the interpretation of the definitions and the fidelity to the mathematics open to inspection. It is a local test, separate from the Left to Solve checker.
