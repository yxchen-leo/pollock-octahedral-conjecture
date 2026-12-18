# Verification records

| File | Meaning |
| --- | --- |
| [manifest.json](manifest.json) | Version, computational totals, tool versions, scope, dates and theorem names. |
| [SHA256SUMS](SHA256SUMS) | SHA-256 of every tracked file except this checksum list. Paths are relative to the repository root. |
| [independent/verified.json](independent/verified.json), [strip logs](independent/strips.txt) | Additional traversal after v1.1.0 with separately generated geometry and local predicates. See the [argument and replication commands](../docs/independent-cover.md) and the [table audit](independent/local-audit.json). |
| [paper.log](paper.log) | PDF and source archive checks. |
| [bands.json](bands.json) | Layer sizes and digests, the five intervals, and all endpoints. Recompute with [check_bands.py](../scripts/check_bands.py). |
| [lean.log](lean.log) | Clean compilation, 91 axiom lists, nine type comparisons and fresh replay. |
| [finite.json](finite.json), [exceptions.json](exceptions.json) | Finite inclusions, endpoints, two checks per inclusion and the positive exceptions up to 250. |
| [tables.json](tables.json), [local-audit.json](local-audit.json) | The 95 triples, generated header digests and independent checks of 185,135,483 table entries. |
| [direct.json](direct.json), [grouped.json](grouped.json) | Per-row digests and summaries with work counts and all subdivision counts. |
| [direct-residuals.txt](direct-residuals.txt), [grouped-residuals.txt](grouped-residuals.txt) | Identical ordered lists of the 2,029 cases at the transition between passes. |
| [direct-last.txt](direct-last.txt), [grouped-last.txt](grouped-last.txt) | Final raw outputs after expanding every derivative class. There are no unresolved cases. |
| [threshold.json](threshold.json), [examples.log](examples.log) | A directly checkable witness for $2^{80}$, plus the sample and rejection tests. |

The [release](https://github.com/yxchen-leo/pollock-octahedral-conjecture/releases/tag/v1.1.0) also includes `row-logs.zip`. It holds 118 first-pass text files for each method and the two final logs. Logs use ASCII with LF endings.

## Reading a row

- `A` lists the derivative residues in increasing order. There are 12 in the first pass and 44 in the second.
- `U level y z mask` identifies a pending square. The low corner is $(y/R,z/R)$ and its side length is $2^{-\mathrm{level}}$. Each set bit of the mask indexes one residue in `A`. After expanding a first-pass row, the fourth field of its residual file is the actual residue.
- `S index work remaining` is followed by `visited/passed/limited` for each level starting at 6. A limited case is pending. For the second pass the index counts input records. Work counts need not agree between methods.
- `K depth nodes growth built` gives diagnostic totals for the modular search. The meaning of a recursive call differs between the algorithms. These counts are useful for profiling.

The audit reconstructs the four children of each unpassed case **by count** and checks the residual lists, masks, derivative images, lifts and final totals. The optional row archive permits comparison to each raw first-pass log. To verify the arithmetic of the individual pass decisions, perform the [full recomputation](../docs/reproduction.md).
