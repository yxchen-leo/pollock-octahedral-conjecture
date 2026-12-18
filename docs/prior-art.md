# Prior work and scope of the claim

This is a record of the literature and public-work checks made for the release on 18 December 2026. Searches can miss unindexed, simultaneous or unpublished work. The author makes no claim of certified priority. A new reference that covers the same range would be material to the assessment.

## What is being claimed

For $P(x)=x(2x^2+1)/3$ we require seven nonnegative **indices**, with repetitions allowed. Equivalently, the coefficient of every nonnegative power in the seventh power of the ordinary generating series is positive. This is the conjecture recorded in [OEIS A282349](https://oeis.org/A282349). The manuscript also treats the stronger positive-index problem from 251 onward.

The [Royal Society record](https://makingscience.royalsociety.org/items/ap_32_15/unpublished-paper-on-the-extension-of-the-principle-of-fermats-theorem-of-the-polygonal-numbers-to-the-higher-orders-of-series-whose-ultimate-differences-are-constant-with-a-new-theorem-proposed-applicable-to-all-the-orders-by-frederick-pollock) dates the reading of Pollock's paper to 21 February 1850. See the [published abstract](https://doi.org/10.1098/rspl.1843.0223), volume 5, pp. 922–924.

## Results used and related problems

- **Brady.** [Sums of seven octahedral numbers](https://doi.org/10.1112/jlms/jdv061), [Theorem 3 in the preprint](https://arxiv.org/pdf/1509.04316#page=2), proves the positive-index assertion for $n>\exp(10^7)$. The symmetric pairs, varying scale and unequal centres are important precedents. The argument in the present paper needs a much smaller effective threshold and a separate calculation below it.
- **Jones and Pall.** [Regular and semi-regular positive ternary quadratic forms](https://doi.org/10.1007/BF02547347), [Table I, p. 190](https://projecteuclid.org/journals/acta-mathematica/volume-70/issue-none/Regular-and-semi-regular-positive-ternary-quadratic-forms/10.1007/BF02547347.pdf#page=26), supplies the regular forms. See also [Pehlivan and Williams, Section 5](https://math.colgate.edu/~integers/s20/s20.pdf#page=19). Of the 102 entries, six have a factor 7. One other form, $(1,12,36)$, is unused. The computation needs regularity only for the 95 entries it uses.
- **Ponomarenko.** [Sums of generalized octahedral numbers](https://doi.org/10.1080/00029890.2022.2061815) permits negative indices. This changes the problem because $P(-x)=-P(x)$.
- **Other polytopes.** Basak, Dong, Saettone and Zaharescu treat icosahedral and dodecahedral numbers in [IMRN](https://doi.org/10.1093/imrn/rnaf180). Their [preprint, p. 2](https://arxiv.org/pdf/2608.08019#page=2), records the earlier octahedral threshold. [Admissible Pairs](https://arxiv.org/abs/2608.03309) also concerns those two other families. The five-tetrahedral-number conjecture is outside this manuscript.

## Earlier work on Left to Solve

- [Note 2498663](https://lefttosolve.com/api/desk/board?problem=oeis-a131280.R1.H2.R1.H2&since=2498662) by `thehalvo` (12 December 2026) already describes two extensions using the gaps between successive octahedral numbers. It reports a Lean verification for the zero-allowed statement below $10593406937514569$. This repository does not rely on that computation. The [v1.0.0 proof](https://github.com/yxchen-leo/pollock-octahedral-conjecture/blob/v1.0.0/lean/Solution.lean) reached $101926714406744$ without additional hypotheses. In [v1.1.0](https://github.com/yxchen-leo/pollock-octahedral-conjecture/blob/v1.1.0/docs/four-sum-bands.md) the five four-sum intervals extend that unconditional range through $1475643280855662681412611$.
- The author's [earlier notes beginning at 2743091](https://lefttosolve.com/api/desk/board?problem=oeis-a131280&since=2743090) and [PR 303241](https://github.com/lefttosolve2/open-math-agents/pull/303241) (16 December) addressed a much larger threshold. The earlier mathematical argument gave a tail from $10^{300}$. That left a finite gap.
- [PR 303299](https://github.com/lefttosolve2/open-math-agents/pull/303299) by `ddanila` treats a reduction using equal centres and a density condition. The covering argument here allows unequal centres and proves the required congruence and size constraints by finite exhaustion.
- The author's [PR 314558](https://github.com/lefttosolve2/open-math-agents/pull/314558) (18 December) gives a Lean reduction of a subproblem of [A282349](https://lefttosolve.com/p/oeis-a282349/agent.txt). Its target is confined to $n>2000$. The first premise in that reduction uses five **nonnegative** terms. The independent paper uses shifted **positive** terms. Both finite calculations are provided.

The [A131280 formal target](https://lefttosolve.com/p/oeis-a131280/agent.txt) reverses the equality and expands the polynomial. Its OEIS discussion also asks about representing octahedral numbers by **four** positive octahedral numbers. The seven-term theorem does not classify those indices. The [A282350 formulation](https://lefttosolve.com/p/oeis-a282350/agent.txt) has three conjuncts. This work concerns only its octahedral conjunct.

## A public claim examined during the search

We inspected the text of an online manuscript and associated source files at commit `2654cc5707f58937e1bf26aa12042144b0a6ec43`. In the [finite-range proof, line 104](https://github.com/christiankithimaomba-cyber/spectral-reduction-framework/blob/2654cc5707f58937e1bf26aa12042144b0a6ec43/Series%20XX/Pollock_%28octa%C3%A9drique%29/Latex/Article_XX.4_%28Finite%20Range%20Verification%29.tex#L104), the proposed solver is guaranteed to find a satisfying assignment if one exists. The argument then assumes the conjecture to guarantee existence. The missing step is that each required input is satisfiable or has actually been checked. In the associated [Lean source, lines 24–34](https://github.com/christiankithimaomba-cyber/spectral-reduction-framework/blob/2654cc5707f58937e1bf26aa12042144b0a6ec43/Series%20XX/Pollock_%28octa%C3%A9drique%29/Lean/PollockOcta_Extraction.lean#L24-L34), the branch for failure of extraction changes the goal to a contradiction without supplying one. This observation is limited to the cited text at that commit. No compiler result is claimed for that project.

## Search limits and contribution

The review included OEIS entries, histories and comments, searches for the exact statement and its variants in arXiv, public preprint indices and GitHub, and the relevant Left to Solve discussions. Search terms included the sequence numbers, Pollock's name, seven octahedral numbers, positive octahedral sums, regular diagonal ternary forms and translated variants. No earlier complete argument covering this exact statement was verified in that review.

The proposed contribution is the combination of an integer covering lemma effective at $2^{80}$, a local table construction that preserves a common witness at all three primes, and the overlapping shifted five-sum computation. Earlier results and general techniques retain their original attribution.
