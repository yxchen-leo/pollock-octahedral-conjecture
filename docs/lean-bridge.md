# The Lean proof and its checks

The [manuscript index](theorem-map.md) goes from every numbered statement to its Lean declaration. The [proof audit](proof-audit.md) gives its assumptions, dependence on other results and boundary cases. Start with [Complete.lean](../lean/Extension/Complete.lean) for the end of the argument, [PaperAlignment.lean](../scripts/PaperAlignment.lean) for a second transcription of the statements, and [the module guide](../lean/Extension/README.md) for the individual proofs.

**Verification status.** All 16 final theorems have been checked locally. The [core log](../verification/lean-core.log) records the fresh replay through the general covering argument. The [grid report](../verification/grid-checks.tsv) and [final log](../verification/lean-final.log) record the remaining checks. The formal proof has no outstanding mathematical premises.

## The statement to check

Write $P(x)=x(2x^2+1)/3$. Lean uses natural numbers, including zero, for the indices in the original conjecture. The polynomial numerator is divisible by three. Seven terms allowing zero are equivalent to at most seven positive terms by removing or adding zeros. In `Positive 7 n` all seven indices are strictly positive.

The namespace for the final results is `Octahedral.Complete`. The [specifications](../lean/Extension/CompleteSpec.lean) are definitions of propositions. The [proofs](../lean/Extension/Complete.lean) use the same names in a separate Lean environment.

| Declaration | Mathematical content |
| --- | --- |
| `manuscript_main` | All four assertions of Theorem 1.1, including optimality as two equivalences. |
| `pollock` | Every natural number is a sum of seven octahedral numbers. |
| `at_most_seven` | Every natural number admits at most seven positive summands. Zero may be an empty sum. |
| `pollock_positive` | Every integer from 251 onwards admits exactly seven positive indices. |
| `optimal_count` | A fixed count works for all naturals, allowing zero, exactly when the count is at least seven. The obstruction is 17. |
| `optimal_at_most` | A uniform upper bound on the number of positive summands works exactly when it is at least seven. |
| `optimal_threshold` | A starting point works for seven positive terms exactly when it is at least 251. The obstruction is 250. |
| `positive_exceptions` | The cardinality is 85 and membership agrees with failure at every positive integer. The [enumeration](../verification/exceptions.json) supplies the list in decimal form. |
| `a282349` | Every coefficient of the seventh power of the ordinary generating series is positive. [SeriesCount.lean](../lean/Extension/SeriesCount.lean) identifies the coefficients with counts of ordered tuples. |
| `a131280` | The same seven-term assertion with the polynomial expanded and the equality reversed. This addresses the comment on [A131280](https://oeis.org/A131280). The four-positive-term sequence has a different definition. |
| `regularity`, `local_global` | The 95-form input `JonesPall` and its fixed-precision consequence `H2`. |
| `finite_cover` | Integer grid witnesses with unbounded modular parameters satisfying the stated divisibility conditions. |
| `manuscript_cover` | Lemma 4.1 with the exact minimum, a permutation, positive multipliers and all three coefficients bounded by 240. |
| `cover` | The original formulation `H3` obtained from the vector statement. |
| `large` | The seven positive terms for every $n\ge 2^{80}$. |

## A statement using only Lean's base library

[PolynomialStatement.lean](../scripts/PolynomialStatement.lean) imports only `Init`. It uses the equation $3n=\sum_i(2x_i^3+x_i)$ on natural numbers and spells out the two sharp bounds, the examples 17 and 250 and all 85 positive exceptions. An empty list has sum zero. The statement uses no project definitions, division or computed lookup tables.

[PolynomialCheck.lean](../scripts/PolynomialCheck.lean) proves the equivalence of the equations in both directions for every tuple length. The proof expands each numerator, factors three out of the sum and cancels it. The theorem `PollockPolynomial.checked` proves the independent statement from the completed results. The full command builds the statement with an isolated search path, replays it from a fresh environment, and only then imports the proof to check the equivalences and conclusion. The [log](../verification/lean-polynomial.log) includes the five axiom reports and a separate dependency walk. To inspect the statement alone, run `lean ../scripts/PolynomialStatement.lean` from `lean/` with the pinned toolchain.

## How the hypotheses are supplied

The [v1.1.0 interface](../lean/Solution.lean) is preserved. Its four full-range implications still take `JonesPall` and `H3`. A clean axiom report on those implications alone cannot establish either premise. Five earlier results, including the finite bound $1475643280855662681412611$, take no such arguments.

1. The [four-sum bands](four-sum-bands.md), the [shift of the indices](../lean/FiveTransfer.lean) and two gap estimates handle the finite range. [OctahedralSharp.lean](../lean/OctahedralSharp.lean) checks the two obstructions and the explicit sum at $2^{80}$.
2. [JonesPallProof.lean](../lean/Extension/JonesPallProof.lean) proves regularity for the 14 remaining forms, then all 95 used in the cover. The [regularity index](regularity.md) lists each form, its proof and any regularity premise of the transfer step. [JonesPallTable.lean](../lean/Extension/JonesPallTable.lean) includes the seven unused entries for the precise statement in Section 3. [PadicBridge.lean](../lean/Extension/PadicBridge.lean) and [PaperRegular.lean](../lean/Extension/PaperRegular.lean) justify the passage to and from the usual local condition. The existing [precision](../lean/PrecisionLift.lean) and [transfer](../lean/RegularTransfer.lean) proofs then yield `H2`.
3. [GridEngine.lean](../lean/Extension/GridEngine.lean) defines the computational tests. [GridSound.lean](../lean/Extension/GridSound.lean) proves the implication from coverage of the 15,104 tiles to the mathematical witnesses. [PaperCover.lean](../lean/Extension/PaperCover.lean) connects them with the exact statement in the manuscript. The generated `GridCertificate` module supplies `Octahedral.Grid.all_tiles : Octahedral.Grid.Tiles 0 15104`.
4. The [large-range argument](../lean/OctahedralLarge.lean) uses the symmetric-pair identity, integer rounding and the overlap of the two ranges. The final proofs apply these arguments to the regularity and covering theorems.

The sign and denominator conventions also have direct checks. [PaperSums](../lean/Extension/PaperSums.lean) proves the equivalence with positive summands for every count and compares the strictly increasing decimal list with the exception set. It takes the quotient in (1.3) in the rationals and the representing vector over the integers. [PaperLocal](../lean/Extension/PaperLocal.lean) shows that the reduced denominator of the auxiliary target divides $3^b$ and verifies the dyadic inverse, the test at three and the precision of the three local parameters.

[PaperTraversal](../lean/Extension/PaperTraversal.lean) relates the rational tests to the integer numerators. For a fixed family of candidates and state, `grouped_children` proves that testing the 27 children separately gives the same result as collecting masks for the nine pairs of residues. It allows the substitution to depend on the child and treats depth zero and newly available candidates explicitly.

The comparison of Example 5.2 includes the actual choices at the threshold. The predicate `CutoffParameters` checks the integer rounding, the two corners and the covering congruence. The proof of `cutoff_local` uses the 16, 9 and 25 coordinate triples from the [numerical example](../verification/threshold.json). Euclidean division places every required lift in one of those rows. The [interface check](../scripts/check_interfaces.py) compares their order and values and reads the seven indices from the manuscript. The comparison of Example 3.7 also proves that the least positive value of the form is four.

The direct and grouped C traversals in Sections 6–8 and the [independent calculation](independent-cover.md) provide additional checks. The formal proof uses its own traversal in Section 9. It verifies the arithmetic and coverage of the generated witnesses. It does not prove a general correctness theorem for the C compiler, search programs, operating system, performance figures or saved logs.

## Reproduce from source

Use Python 3.10 or later, Git, Elan, Lean 4.33.1 and the nine exact package revisions in [lake-manifest.json](../lean/lake-manifest.json). The Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. Begin in the repository root and prepare the pinned dependencies once.

```sh
cd lean
lake exe cache get
cd ..
```

Choose the check that matches your question. All commands start at the repository root.

```sh
python -B lean/Extension/check.py --sources-only
python -B lean/Extension/check.py --piece 263
python -B lean/Extension/check.py
python -B lean/Extension/check.py --full --jobs 4
```

- `--sources-only` checks inventories and audit lists without compiling any proofs. Use `python -B scripts/check_paper_map.py` to check the manuscript index too.
- `--piece 263` regenerates the proof of tiles 2104 through 2111 from scratch, compares its source digest, compiles it and runs both the incremental and the fresh kernel replay. Any index from 0 through 1887 can be selected. This small check needs Python, the pinned Lean toolchain and its C compiler. It uses only `Init`, `GridData` and `GridEngine` as imports. One such check verifies a single range of tiles and says nothing about the other ranges or the mathematical interpretation of the checker.
- The default build compiles the twelve original modules, the 105 additional core modules and the final specification in a fresh temporary directory. It checks the original 91 axiom reports, 619 additional reports and nine original type comparisons. It runs `leanchecker -v --fresh ExtensionAudit`. A separate compilation and replay of `PaperAlignment` checks all 17 numbered entries. The two modules that state the specifications, `Challenge` and `CompleteSpec`, are also replayed separately. This mode stops before constructing the grid.
- `--full` adds the complete grid, the two final modules, the final type comparisons and the independent polynomial check. The default compiler for the search is the pinned `leanc`. A C11 compiler supporting signed 128-bit integers can be selected with `--cc`. The job count controls concurrent grid checks. The default is one. A full check can require many CPU-days and several GiB of temporary storage in addition to Mathlib. Allow extra space for the optional source cache, and reduce the job count if memory is tight.

For an existing installation you can pass `--mathlib /path/to/packages/mathlib --packages /path/to/packages --lean-bin /path/to/toolchain/bin`. Use `--tmp` with an existing writable parent directory for the build. Use `--proof-cache /path/to/cache` to retain compressed Lean sources across runs. Every source is checked against the [source digest list](../verification/grid-sources.sha256). Cached compiled declarations are never used as evidence by the full command. The dependency check assumes a trusted installation of Lean and the pinned external libraries.

## A small rejection test

To see which changes the kernel detects, use a source cache for the sample. Choose an empty directory for the first run.

```sh
python -B lean/Extension/check.py --piece 263 --proof-cache build/hints
python -B scripts/test_grid.py build/hints
```

The [test](../scripts/test_grid.py) checks the piece digest, extracts the first tile and compiles the original proof. It then modifies copies in a temporary directory. Removing the evidence fails the candidate check. Changing the tile index or omitting the last of 48 jobs fails the area check. Claiming the adjacent tile as well fails the range type check. The test requires the expected Lean diagnostic in each case. The test rejects a compiler crash or an unrelated diagnostic.

## Recheck the counts in Table 4

The unnumbered counting assertions can be checked with `python -B scripts/check_gram.py --lean`. The [Lean enumeration](../scripts/PaperCounts.lean) imports only `Init`. The theorem `pair_criterion` identifies its first domain with the square-free divisors and permitted unit classes. The theorem `mem_matrices` gives the bounds and determinant of its second domain before the minor tests. In each of the four rows the count theorems prove absence of duplicates and the length of each list. The script also computes the rows independently in Python and checks the theorem statements. This additional check is separate from the full proof of the conjecture.

## Interpret the checks

The [original comparator](../scripts/CheckTypes.lean) compares `Challenge` with `Solution`. The [final comparator](../lean/Extension/grid/Compare.lean) loads `CompleteSpec` and `Complete` separately, checks the import boundary, then compares the universe parameters and Lean expressions for all 16 statements. Only the proof environment may import `GridCertificate`. The two sides share definitions. The [second transcription](../scripts/PaperAlignment.lean) checks the translation of the mathematical statements, including the order of quantifiers and the prime powers in the local tests. Reading the actual formulas is still necessary when checking fidelity to the paper.

For each grid piece the generator emits ordinary Lean declarations and natural-number data. The kernel checks the computations using `decide +kernel`. The full driver compiles and replays each of the 1,888 pieces, the 118 batches and `GridCertificate`, then `Complete` and `CompleteAudit`. These replays start from the checked imports. A single fresh replay of the entire transitive closure of the final module is not part of that procedure. The [text check](../lean/Extension/grid/proof_records.py) reads the entire source of each generated proof. It permits a fixed sequence of declarations, numerical data assembled with bitwise operations, and the expected proof terms. It checks the interval endpoints again when collecting logs. Use `--grid-report grid-checks.tsv` with `--full` to save these data in a new file.

The final audit includes the grid theorem and all 16 exported results. The permitted logical dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The recorded run was split into stages. The proposal generator, compiler and replay checker could work on different pieces at the same time. The full set of digests was then checked. A second run of the generator rebuilt all 1,888 proposals, and the uncompressed sources agreed byte for byte. The core command was also repeated in a clean source directory. Its log matched the staged checks. The final build used the clean core objects and checked that the grid imports were byte-identical to those used in that build. The public command uses dependency order. It regenerates the sources or reads the optional source cache.

Each of the 118 batches was also replayed in a fresh environment, including its 16 pieces, `GridEngine`, `GridData` and Lean’s core library. The [batch record](../verification/grid-fresh.tsv) binds each result to the source and compiled file hashes in the [grid report](../verification/grid-checks.tsv). To include this additional check, use the command below with two new paths.

```sh
python -B lean/Extension/check.py --full --jobs 4 --grid-report local-grid.tsv --fresh-batches local-fresh.tsv
```

The [proof path check](../scripts/CheckProofPaths.lean) reads the compiled proof terms of the main theorem, the seven-term assertion and its positive-index version. It follows references to the finite range, regularity and the grid. For the regularity input it checks that all 14 base cases occur. A separate path through Table I reaches the seven extra entries. In the grid it checks direct references from the whole range to every batch, piece, tile and slice at the corresponding level. The verifier compares the counts in the [path log](../verification/lean-paths.log) with all 1,888 piece rows in the grid report. These checks establish which proofs occur in this construction. They make no minimality claim.

The [dependency walk](../scripts/CheckDependencies.lean) also starts from every local declaration in the selected modules, including private theorems. It follows constants in compiled types and bodies to the axioms, independently of the printed lists. The main verifier walks the core with the paper comparison, the separate original challenge, the generated and final modules, and the two polynomial modules. The separate Table 4 check adds a fifth walk for `PaperCounts`. The two environments with competing declaration names stay separate.

## Scope of the local comparison

The original `python -B scripts/check_lean.py`, the default Lake target and [comparator.json](../lean/comparator.json) still describe the smaller archived development. The configuration lists nine declarations from `Solution`. Its four all-range implications retain their hypotheses. To verify the 16 unconditional results in `Complete`, use the full command above. Its [type comparison](../lean/Extension/grid/Compare.lean) is a local check.

A Palomar submission of the full proof would require separate preparation. The [submission guide](https://palomar-registry.org/how-to-submit) consulted on 21 December 2026 requires a fixed public commit, a module header in each Lean source and an independent challenge. This working tree contains files without that header. The local [specification](../lean/Extension/CompleteSpec.lean) imports project definitions. The separate polynomial statement has no such imports, but the existing comparator still targets the original nine declarations. The full build generates the grid modules in a temporary directory. Running the local scripts neither submits a project nor establishes an external review outcome.
