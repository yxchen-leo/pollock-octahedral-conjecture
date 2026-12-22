# Version history

## Working revision after v1.1.0

- The [new formalization](lean/Extension/README.md) proves all 14 remaining regularity cases, the 95 entries used by the proof and all 102 entries of Jones and Pall's Table I. The separate covering checker uses three lifted roots. Its proofs cover all 15,104 tiles, discharging the last premise. All 16 final theorem types match their separate specifications.
- [Section 9](paper/sections/09-kernel.tex) describes the new mathematics. The [theorem map](docs/theorem-map.md) links every numbered statement, definition and example to Lean. The full verification command builds and checks the generated grid before the final conclusions.
- The earlier proof files, historical release and platform submissions are unchanged. The [citation files](CITATION.cff) identify the released snapshot.

## Additional covering check · 18 December 2026

[Independent implementation and argument](docs/independent-cover.md) for the same finite lemma, with the [complete strip logs](verification/independent/strips.txt). The manuscript, its tagged release, the first two traversals and the Lean sources are unchanged. The additional check does not remove either Lean hypothesis.

## v1.1.0 — 18 December 2026

The finite proof is now checked in Lean beyond the start of the large range.

- [Section 8.3](paper/sections/08-audit.tex) and [FourBands.lean](lean/FourBands.lean) give five intervals of four-sums that imply the required five-sum statement. A [Python check](scripts/check_bands.py) reproduces the intervals without a compiler.
- `ShiftedFive` and the unshifted five-sum assertion with zero allowed are theorems. The four all-range declarations now take only `JonesPall` and `H3`. Code calling them should omit the old first argument.
- The unconditional bound in `finite_checked` rises from $101926714406744$ to $1475643280855662681412611$. The new audit covers 91 named theorems and nine independent type specifications.
- The large-range tables, cover program, full runs, row logs and numerical conclusions are unchanged. The workflow now uses a pinned Node 24 checkout action.

## v1.0.0 — 18 December 2026

Initial public preprint and replication package.

- A finite covering argument from $2^{80}$ and an overlapping argument below it, including the positive threshold 251 and the two sharpness examples.
- Both shifted and unshifted five-sum computations, the regular-form lists, two traversals and numerical records for all rows.
- A single-input search and a separate substitution checker.
- A partial Lean formalization with 69 checked theorems and seven compiled statement comparisons. The three inputs to the all-range implications are identified in the [v1.0.0 scope document](https://github.com/yxchen-leo/pollock-octahedral-conjecture/blob/v1.0.0/docs/lean-bridge.md).
- A PDF, a TeX-only archive, an archive of the raw row logs and their release hashes.

The preprint is available for independent review. A separate Left to Solve submission covers a reduction.
