# Guide to the calculations

This directory contains numerical checks. The [formal proof](../lean/Extension/README.md) reuses the independent list of proposed substitutions and part of the search code when generating Lean terms. The [kernel checker](../lean/Extension/GridEngine.lean) verifies the proposals from the definitions. Use the [Lean guide](../docs/lean-bridge.md) to build the proof.

Run [scripts/verify_all.py](../scripts/verify_all.py) from the repository root to recompute and compare the records. The Python code uses only the standard library. The C code uses C11 and the GCC/Clang extension `__int128`. The wrapper uses signed overflow traps. See the [reproduction guide](../docs/reproduction.md) for commands and the [paper](../output/pdf/PollockOctahedral.pdf) for proofs.

The [additional covering implementation](independent/) added after v1.1.0 takes the 95 triples from the Lean statement. It does not import the two original traversals or their table builder. See its [argument and commands](../docs/independent-cover.md).

## Finite intervals

[check_positive.py](check_positive.py) computes the small sets, the exact exceptions, the two translated-interval extensions and the overlap. All the long computations below include the upper endpoint $2^{38}-1$.

| Program | Terms | Long-interval test |
| --- | --- | --- |
| [positive_residuals.c](positive_residuals.c) | $P(i+1)-1$ | Four-sum table below twice the maximum gap. For each missing remainder try smaller fifth terms. |
| [positive_five.c](positive_five.c) | $P(i+1)-1$ | Enumerate three-sums, add a fourth term by shifts, then cover the output in 64-bit blocks by shifts for the fifth term. |
| [pollock_residuals.c](pollock_residuals.c) | $P(i)$ | Companion four-sum calculation with the index zero allowed. |
| [pollock_five.c](pollock_five.c) | $P(i)$ | Companion block calculation. |

The shifted inclusion begins at 14,169. Its two algorithms check the same statement with different stored sets and search directions. The unshifted pair checks the companion inclusion beginning at 11,580. Below those endpoints the exact small masks identify the omissions. All four outputs are recorded in [finite.json](../verification/finite.json).

## Local lists and tables

[forms1.json](forms1.json) and [forms2.json](forms2.json) store chosen triples in the format `[f, [[h,g], ...]]`. For each pair there must be a permutation of $f$ and positive integers $b_i$ with $f_i b_i^2=h g_i$. All triples are checked before use. A complete search for useful triples is unnecessary. Omitting a candidate can only remove a possible witness.

[tables.py](tables.py) reconstructs Jones and Pall's list from Table I and checks the proposed substitutions. For each prime it forms all weighted sums of three squares modulo the specified large power. Only low residues for which **every** high lift occurs are allowed. For each fixed pair of parameters the three Boolean vectors form an outer product. The union over pairs is taken before intersection over unobserved higher digits. Identical rows share storage.

[check_tables.py](check_tables.py) and [check_tables.c](check_tables.c) use a separate multiplication check and ordinary residue lists to audit every compressed entry at both the full and partial precisions. [check_interfaces.py](../scripts/check_interfaces.py) matches the distinct triples with the Lean declarations.

## Covering calculation

[verify.py](verify.py) creates fresh generated headers, builds both passes and starts one process for each first-pass row. It parses all summaries and builds the input to the last pass. The two traversals share [cover.c](cover.c), including grid arithmetic, the interval endpoints, geometric checks, and subdivision. Each candidate shift lies in an interval whose extreme corners are checked again by integer cubes.

- [direct.h](direct.h) evaluates the polynomial in the three local parameters and visits the 27 possible next triples one by one.
- [grouped.h](grouped.h) forms the coefficients with a common denominator and computes the masks for all 27 next triples together. The quadratic carry at depth zero and the term for the exponent zero are included.

Both use derivative classes at 2, a tree of residue triples at 3, and a 50-bit set of states at 5. A branch can pass only when its set is empty or every child passes. Exceeding a work limit makes the cell pending. In the first pass, such a cell is subdivided or carried over. The last pass lifts all recorded classes before refining further. Any case left at the end fails the run.

The shared code and distinct code paths are identified here to clarify what agreement between the two runs tests. Saved counters alone cannot justify a positive decision at a cell.
