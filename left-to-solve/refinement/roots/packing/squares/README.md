# A common partition for the arithmetic tests

The [reduction](reductions/oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.lean) separates two elementary lemmas from the finite calculation in [the previous step](../README.md). It uses the rectangle of integer pairs

$$
60\,817\,408\le y<122\,683\,392,\qquad
0\le z<268\,435\,456.
$$

There are $16\,607\,023\,625\,928\,704$ pairs. A family of **at most 230,957 disjoint squares** covers them. Each side is a power of two between $2^9$ and $2^{20}$. The family is chosen once, before the modular parameters. This is an upper bound on the number of squares, with no minimality claim. The modular witnesses can depend on the square and the arithmetic state.

## H1. Interpolate the two corners

Write $(Y,Z)$ for the lower left corner of a square of side $h$. Both intervals are half-open. Fix a shift $J$ satisfying $Z+h\le J\le Y+Z$ and set $c=Y+Z+h-J$. The two extreme integer points $(Y,Z+h-1)$ and $(Y+h-1,Z)$ have the same value of $y+z-J+1$, namely $c$. For fixed nonnegative $L,U$, the [first lemma](proofs/oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H1.lean) takes

$$
c^3+L\le Y^3,\qquad (Y+h)^3\le c^3+U
$$

to the required inequalities at every point in the square. Write $b=y+z-J$. Then $z<J$ and

$$
(b+1)^3+L\le y^3,\qquad (y+1)^3\le(b+1)^3+U.
$$

The proof uses the monotonicity of $(a+t)^3-a^3$ in $a$ for $a,t\ge0$. Each shift and each local representation can be kept fixed while the point moves within its square. In the reduction, the list of 95 form codes is written as an initial value and successive differences. Lean checks the equality with the full list.

## H2. Account for every lattice point

The [second lemma](proofs/oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H2.lean) counts the finite disjoint union of the squares. A half-open square of integer side $h$ has $h^2$ points. Containment in the rectangle and equality of the cardinalities therefore give coverage, including the extreme rows and columns.

## H3. Obtain one partition from the grid

* [SquareBudget.lean](SquareBudget.lean) adds a leaf count to the recursive search. A complete mask stops a branch with cost one. An exhausted search costs 230,958, more than the whole budget. Each slice still needs its original Lean proof.
* [squares.py](squares.py) recovers the square addresses in the generated source, takes the strict ancestors of these addresses in each tile and proposes a budget of one plus three times the number of distinct ancestors. This counts leaves because a split replaces one square by four. The estimates are checked in Lean. The generator uses the private checked slice declarations through a Lean module import. It does not change the original proof files.
* The 15,104 tiles are processed in 118 groups of 128. Tile 5770, numbered from zero, allows twelve levels including its root. Each other tile allows seven. The aggregate budget is 230,957.
* [SquareGeometry.lean](SquareGeometry.lean) constructs the finite disjoint partition. A state covered at an ancestor can use its witness throughout any descendant. The proof bounds the side lengths and counts the total area.
* [SquareLift.lean](SquareLift.lean) uses the common square to obtain both endpoint tests for the same word. It then transfers the three-root argument and the count of disjoint ternary classes to the stronger statement. The [replay script](replay_squares.py) extracts the shared helper lemmas from the preceding route. It leaves out the old pointwise proof and its grid certificate import.

## Reproduction

From the repository root, use the [pinned dependencies](../../../../README.md#reproduction) and choose one of the following modes.

~~~sh
python -B left-to-solve/refinement/roots/packing/squares/replay_squares.py --fetch --sources-only
python -B left-to-solve/refinement/roots/packing/squares/replay_squares.py --fetch --steps-only
python -B left-to-solve/refinement/roots/packing/squares/replay_squares.py --fetch --full --jobs 4
~~~

The first mode checks the inputs and assembles both audit programs. The second compiles the statement and reduction chain, the two short proofs and the implication from the finite square assertion. Only the last mode builds the full grid and the square proofs and audits both catalogue targets. It runs eleven statement guards and fourteen axiom checks. The full calculation is substantial. The smaller number of geometric cases does not remove the arithmetic certificates or the cost of rebuilding the grid.

Use `--oma PATH` in place of `--fetch` to supply a local copy of the pinned upstream inputs. The options for Lean, Mathlib, temporary storage, worker count and proof source caching agree with the parent replay. A cache supplies proof sources only. The full mode always checks them in a fresh work directory.
