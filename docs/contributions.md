# Contributions and provenance

**Author** — Chen Yanxi (GitHub `yxchen-leo`). The author presents this version as a preprint for review.

**AI assistance** — The v1.1.0 release records OpenAI Codex (`gpt-6.3-astra`). OpenAI Codex also assisted with the mathematical construction, searches, formal proofs, verification and writing for this revision. No specific model identifier is asserted for the new work. The verification is local to this project. A check by the Lean kernel does not imply outside peer review.

## Mathematical antecedents

Pollock posed the problem. The pairing identity, a variable scale and unequal centres have precedents in [Brady](https://arxiv.org/abs/1509.04316). The list of forms is from [Jones and Pall](https://doi.org/10.1007/BF02547347). The new Lean proof establishes regularity for the listed entries. The construction of ternary forms by auxiliary primes and reduction is related to [Blackwell, Durham, Thompson and Treece](https://arxiv.org/abs/1508.02694) and [Rainear and Thompson](https://arxiv.org/abs/2206.00589). The interval method has a direct precedent in a public [Left to Solve note](https://lefttosolve.com/api/desk/board?problem=oeis-a131280.R1.H2.R1.H2&since=2498662) by `thehalvo`. An earlier [reduction by ddanila](https://github.com/lefttosolve2/open-math-agents/pull/303299) studies the equal-centre case and derives a density estimate under a three-square hypothesis. [Prior work](prior-art.md) gives further detail and the limits of the search.

The mathematical proposal here is a covering construction small enough to join the two ranges. At a fixed triple, each admissible rescaling contributes an outer product of three Boolean vectors. Their union records the existence of **one** rescaling that works at all three primes. Intersecting the resulting table over unobserved digits is safe. Choosing a different rescaling for each prime can be wrong, as Example 3.7 shows. This is a finite Boolean tensor construction. No theorem about asymptotic tensor spectra is invoked.

## Relation to the platform reduction

The single file in [PR 314558](https://github.com/lefttosolve2/open-math-agents/pull/314558) concerns the target for $n>2000$. The pull request was merged on 20 December 2026 (UTC). Its theorem `main` takes the three premises `H1`, `H2` and `H3`. The revision examined here is [f3e005f](https://github.com/lefttosolve2/open-math-agents/blob/f3e005f562150287fcd6ffae7820922c26f6e50a/reductions/oeis-a282349.R1.H2.R1.H2.R2.lean). The SHA-256 of the file is `4b94d15cc60177566dc8d3999761bfbf49d479e8cae4f51b4e2615ce4ebc5fc2`.

- Its premise `H1` is the five-term interval $[11580,274877906943]$ with index zero allowed. The two `pollock_*.c` programs verify that auxiliary calculation. The theorem `Octahedral.nonnegative_five` in [Solution.lean](../lean/Solution.lean) now proves this mathematical statement directly in Lean.
- Its `H2` and `H3` are the regularity implication and the finite covering statement. The standalone project proves the regularity input and derives `H2`. The [covering proof](../paper/sections/09-kernel.tex) uses separately checked tile witnesses for `H3`.
- The paper strengthens the conclusion to exactly seven positive terms from 251 onwards. Its five-term input uses a shift and different endpoints. The two `positive_*.c` programs implement this part. Version 1.1.0 adds a proof using [five intervals of four-sums](four-sum-bands.md). Lean derives the shifted statement without reading either program or any external output.

The standalone Lean project uses its own namespace and builds against pinned Mathlib. It does not import the platform's problem repository. A successful check of a reduction leaves the reduction's premises to be proved. The merge applies to the single reduction file. The full proof of the conjecture in this repository is a separate development, offered for independent mathematical review. No ranking or credit for the full result is claimed.

## Source material and rights

The project contains original mathematical exposition, local inputs, source files and verification outputs. The five [ThreeSquaresLib sources](../lean/Extension/ThreeSquaresLib/) are by Juan Pablo Traverso Gianini, copied from [revision 783ec66b0db2](https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5) with LF normalization under [Apache-2.0](../lean/Extension/ThreeSquaresLib/LICENSE). The [checker](../lean/Extension/check.py) verifies their individual hashes. External scans, platform snapshots and private development logs are excluded. The build and audit scripts adapt the author's earlier Apache-licensed projects listed in [NOTICE](../NOTICE). Consult [CITATION.cff](../CITATION.cff) and [citation.bib](../citation.bib) for citation details.
