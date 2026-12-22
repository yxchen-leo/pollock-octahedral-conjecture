# Verification records

| File | Meaning |
| --- | --- |
| [manifest.json](manifest.json) | Version, computational totals, tool versions, scope, dates and theorem names. |
| [SHA256SUMS](SHA256SUMS) | SHA-256 of every tracked file except this checksum list. Paths are relative to the repository root. |
| [independent/verified.json](independent/verified.json), [strip logs](independent/strips.txt) | Additional traversal after v1.1.0 with separately generated geometry and local predicates. See the [argument and replication commands](../docs/independent-cover.md) and the [table audit](independent/local-audit.json). |
| [paper.log](paper.log) | PDF and source archive checks. |
| [bands.json](bands.json) | Layer sizes and digests, the five intervals, and all endpoints. Recompute with [check_bands.py](../scripts/check_bands.py). |
| [lean.log](lean.log) | The original v1.1.0 build with 91 axiom lists, nine type comparisons and fresh replay. |
| [paper-map.json](paper-map.json) | Ordered correspondence for all numbered results, definitions, examples, equations and tables. The [rendered index](../docs/theorem-map.md) links to the statements and proofs. |
| [lean-core.log](lean-core.log) | Clean build through the general checker, original type comparisons, fresh core replay, paper comparison, the first two dependency walks and separate specification replays. |
| [lean-axioms.log](lean-axioms.log) | The 619 additional core axiom reports, covering the public proof lemmas in the extension and the imported three-square theorem. |
| [lean-counts.log](lean-counts.log) | Separate check of the two count columns in Table 4 with 15 axiom reports, fresh replay, and a dependency walk. |
| [grid-sources.sha256](grid-sources.sha256) | SHA-256 of each of the 1,888 regenerated piece sources, in order. The name is relative to the generator's working directory. |
| [grid-checks.tsv](grid-checks.tsv) | Intervals, counts, source and compiled file digests and replay markers for all 2,007 generated modules. |
| [grid-fresh.tsv](grid-fresh.tsv) | All 118 additional fresh replays of the batches and their imports. Each digest covers the 16 piece rows of the grid report followed by their batch row, including the final line feeds. |
| [lean-paths.log](lean-paths.log) | References in the compiled theorem bodies, including the 14 base cases and all 33,446 slice proofs. Each batch row gives the slice counts in its 16 pieces. |
| [lean-final.log](lean-final.log) | Axiom reports for the grid theorem and 16 public results, the 16 type matches, two final replays and the dependency walk through the generated proofs and final modules. |
| [lean-polynomial.log](lean-polynomial.log) | Fresh replay of the statement over `Init`, replay of its proof, five axiom checks and a walk of both modules. |
| [finite.json](finite.json), [exceptions.json](exceptions.json) | Finite inclusions, endpoints, two checks per inclusion and the positive exceptions up to 250. |
| [tables.json](tables.json), [local-audit.json](local-audit.json) | The 95 triples, generated header digests and independent checks of 185,135,483 table entries. |
| [direct.json](direct.json), [grouped.json](grouped.json) | Per-row digests and summaries with work counts and all subdivision counts. |
| [direct-residuals.txt](direct-residuals.txt), [grouped-residuals.txt](grouped-residuals.txt) | Identical ordered lists of the 2,029 cases at the transition between passes. |
| [direct-last.txt](direct-last.txt), [grouped-last.txt](grouped-last.txt) | Final raw outputs after expanding every derivative class. There are no unresolved cases. |
| [threshold.json](threshold.json), [examples.log](examples.log) | A directly checkable witness for $2^{80}$, plus the sample and rejection tests. |

The [release](https://github.com/yxchen-leo/pollock-octahedral-conjecture/releases/tag/v1.1.0) also includes `row-logs.zip`. It holds 118 first-pass text files for each method and the two final logs. Logs use ASCII with LF endings.

## Reading the Lean records

The [manifest](manifest.json) separates the current proof from the original `baseline` with its two open premises. Its `computations` field keeps the numerical totals and dates from that earlier release. The current run repeated those calculations. The [full verifier](../lean/Extension/check.py) uses ordinary Lean proof terms for the cover. The numerical logs are separate evidence.

Tile intervals in the TSV are half-open. Each piece covers eight tiles. A batch joins 16 pieces and the last row joins all batches. Only the piece rows contribute to the slice and job totals. A slice groups geometric tests, and a job selects a square, a derivative class and a set of states. The artifact hash records the compiled files of that run. For a portable comparison use the source digest. The [record verifier](../scripts/verify_release.py) checks consistency of the logs and source digests. To rerun the kernel checks, use the [Lean guide](../docs/lean-bridge.md).

## Reading a numerical row

- `A` lists the derivative residues in increasing order. There are 12 in the first pass and 44 in the second.
- `U level y z mask` identifies a pending square. The low corner is $(y/R,z/R)$ and its side length is $2^{-\mathrm{level}}$. Each set bit of the mask indexes one residue in `A`. After expanding a first-pass row, the fourth field of its residual file is the actual residue.
- `S index work remaining` is followed by `visited/passed/limited` for each level starting at 6. A limited case is pending. For the second pass the index counts input records. Work counts need not agree between methods.
- `K depth nodes growth built` gives diagnostic totals for the modular search. The meaning of a recursive call differs between the algorithms. These counts are useful for profiling.

The audit reconstructs the four children of each unpassed case **by count** and checks the residual lists, masks, derivative images, lifts and final totals. The optional row archive permits comparison to each raw first-pass log. To verify the arithmetic of the individual pass decisions, perform the [full recomputation](../docs/reproduction.md).
