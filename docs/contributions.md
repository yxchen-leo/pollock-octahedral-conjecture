# Contributions and provenance

**Author** — Chen Yanxi (GitHub `yxchen-leo`). The author presents this version as a preprint for review.

**AI assistance** — OpenAI Codex, model `gpt-6.3-astra`, was used extensively for the mathematical construction, search, proof development, programming, Lean formalization, checks and writing. The manuscript and the verification files are supplied together so that the arguments and computations can be examined independently. No outside referee report is implied by a successful software check.

## Mathematical antecedents

Pollock posed the problem. The pairing identity, a variable scale and unequal centres have precedents in [Brady](https://arxiv.org/abs/1509.04316). The regularity input is from [Jones and Pall](https://doi.org/10.1007/BF02547347). The interval method has a direct precedent in a public [Left to Solve note](https://lefttosolve.com/api/desk/board?problem=oeis-a131280.R1.H2.R1.H2&since=2498662) by `thehalvo`. An earlier [reduction by ddanila](https://github.com/lefttosolve2/open-math-agents/pull/303299) studies the equal-centre case. [Prior work](prior-art.md) gives further detail and the limits of the search.

The mathematical proposal here is a covering construction small enough to join the two ranges. At a fixed triple, each admissible rescaling contributes an outer product of three Boolean vectors. Their union records the existence of **one** rescaling that works at all three primes. Intersecting the resulting table over unobserved digits is safe. Choosing a different rescaling for each prime can be wrong, as Example 3.7 shows. This is a finite Boolean tensor construction. No theorem about asymptotic tensor spectra is invoked.

## Relation to the platform reduction

The single file in [PR 314558](https://github.com/lefttosolve2/open-math-agents/pull/314558) concerns the target for $n>2000$. The reviewed revision is [f3e005f](https://github.com/lefttosolve2/open-math-agents/blob/f3e005f562150287fcd6ffae7820922c26f6e50a/reductions/oeis-a282349.R1.H2.R1.H2.R2.lean). The SHA-256 of the file is `4b94d15cc60177566dc8d3999761bfbf49d479e8cae4f51b4e2615ce4ebc5fc2`.

- Its premise `H1` is the five-term interval $[11580,274877906943]$ with index zero allowed. The two `pollock_*.c` programs verify that auxiliary calculation. The theorem `Octahedral.nonnegative_five` in [Solution.lean](../lean/Solution.lean) now proves this mathematical statement directly in Lean.
- Its `H2` and `H3` are the regularity implication and the finite covering statement. The standalone project includes the derivation of `H2` from the classical regularity input.
- The paper strengthens the conclusion to exactly seven positive terms from 251 onwards. Its five-term input uses a shift and different endpoints. The two `positive_*.c` programs implement this part. Version 1.1.0 adds a proof using [five intervals of four-sums](four-sum-bands.md). Lean derives the shifted statement without reading either program or any external output.

The standalone Lean project uses its own namespace and builds against pinned Mathlib. It does not import the platform's problem repository. A successful check of a reduction leaves the reduction's premises to be proved. The independent repository is offered for mathematical review, without any assertion of platform acceptance or points.

## Source material and rights

The project contains original mathematical exposition, local inputs, source files and verification outputs. It does not redistribute external scans, third-party proofs, platform snapshots or private development logs. The build and audit scripts adapt the author's earlier Apache-licensed projects listed in [NOTICE](../NOTICE). Consult [CITATION.cff](../CITATION.cff) and [citation.bib](../citation.bib) for citation details.
