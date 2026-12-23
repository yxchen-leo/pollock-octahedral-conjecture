# Bounded local coordinates in the Pollock cover

The [reduction](reductions/oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.lean) keeps the [square partition](../README.md), the shifts, the three roots and the common substitution. It replaces the three unbounded local coordinates by a common power of the prime and three integers between 0 and 10. The local calculation has a [standalone proof](proofs/oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H1.lean).

## The local theorem

Let $(A,B,C)$ be any of the 95 triples in the parent reduction. Put
$Q(x,y,z)=Ax^2+By^2+Cz^2$. Take $p$ from $\{2,3,5\}$ and set $e=3$ at $2$ and $e=1$ at $3,5$. Take arbitrary nonnegative integers $h,k,u$ with $p$ not dividing $u$. The congruence

$$
h Q(x,y,z)\equiv p^k u \pmod {p^{k+e}}
$$

has a solution in nonnegative integers if and only if there are nonnegative integers $n,a,b,c$ with $2n\le k$, $\max(a,b,c)\le L_p$ and

$$
h p^{2n} Q(a,b,c)\equiv p^k u \pmod {p^{k+e}}.
$$

The same $n$ scales all three coordinates of the new representation. The new solution can differ from the original one. It can change with the prime, valuation and target. The scale $h$ is unrestricted in this lemma. In the covering problem the chosen substitution and its scale are fixed across the three prime tests.

| Prime $p$ | Bound $L_p$ | Triple $(A,B,C)$ | $(k,u)$ | Small solution $(a,b,c)$ with $n=0$ |
| --- | ---: | --- | --- | --- |
| 2 | 8 | (1,8,64) | (5,5) | (8,2,1) |
| 3 | 4 | (1,4,36) | (3,2) | (3,3,4) |
| 5 | 10 | (1,5,25) | (2,3) | (10,0,2) |

The examples use $h=1$. For each example Lean rules out every smaller box for all allowed $n$. The bounds are sharp for individual unit targets across the 95 forms. This says nothing about the smallest box sufficient for a different choice of witnesses in the entire cover.

## Why arbitrary exponents are covered

1. Shifting a bit set by the square residues of one coefficient adds that coordinate. The proof checks both directions of this enumeration, including the filters used to require a coordinate prime to $p$.
2. For each form and prime the calculation checks a finite initial range. At a threshold $d$ it verifies one of two conditions. Either all unit classes have small representatives at $d$ and $d+1$, or every zero modulo $p^d$ has all coordinates divisible by $p$. The first case propagates to higher exponents by parity. In the second case, division of all three coordinates by $p$ lowers the target valuation by two. Strong induction gives the unscaled statement for every $k$.
3. To handle an arbitrary $h$, factor the nonzero represented value $Q(x,y,z)$ into a power of $p$ and a unit. Apply the unscaled statement at the valuation of that value, multiply back by $h$ and reduce to the required precision.

These steps appear in `PollockBox.mask_has`, `mask_ok`, `all_checked`, `check_sound` and `scaled_iff`. Lean checks each of the three thresholds attached to every row of the catalogue.

## What the reduction achieves

With the local theorem, `shrink` and `main` prove both directions between the parent square assertion and the bounded one. A uniform box has $11^3=1,331$ candidate triples for each common scale. The full replay obtains the bounded assertion from the checked square construction and passes it back through the reduction to both catalogue statements. It still uses the arithmetic grid. The short proof alone establishes the local bounds and the equivalence.

## Reproduction

From the repository root with the [pinned dependencies](../../../../../README.md#reproduction) ready, choose a mode.

~~~sh
python -B left-to-solve/refinement/roots/packing/squares/coordinates/replay_coordinates.py --fetch --sources-only
python -B left-to-solve/refinement/roots/packing/squares/coordinates/replay_coordinates.py --fetch --steps-only
python -B left-to-solve/refinement/roots/packing/squares/coordinates/replay_coordinates.py --fetch --full --jobs 4
~~~

The first command checks the input digests and assembles both programs. The second checks the local theorem, all three sharp examples, the reductions and the two square lemmas, with five statement guards and thirteen axiom reports. The last command also regenerates the full grid, checks all 118 groups of square bounds and runs fourteen statement guards and twenty-four axiom reports. Rebuilding the grid is computationally intensive. To use local upstream sources, replace `--fetch` with `--oma PATH`. The other options agree with the [square replay](../replay_squares.py).
