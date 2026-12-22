# Counting disjoint ternary residue classes

This is a finite reformulation of [the one-prefix step](../README.md). The [reduction](reductions/oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.lean) uses two general lemmas and a concrete grid assertion. [Packing.lean](Packing.lean) proves that assertion from the checked tiles. The implication back to the one-prefix step uses only the two general lemmas and the grid assertion.

## H1. Count the lifts of a fixed prefix

The [first lemma](proofs/oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H1.lean) concerns an arbitrary predicate $W(t,r)$ unchanged when $r$ is replaced by a congruent integer modulo $3^t$. Fix $L<729$. The class of $L$ modulo $3^6$ has $3^{13}$ representatives in $[0,3^{19})$.

A pair $(t,r)$ with $6\le t\le19$ and $r<3^t$ describes the class of $r$ modulo $3^t$. It contributes $3^{19-t}$ representatives. H1 proves that every lift of $L$ has an admissible depth if and only if some finite set of such pairs has all the following properties.

- Every pair lies under $L$ and satisfies $W(t,r)$.
- No distinct pair contains another. Two intersecting classes of powers of three are nested, so this guarantees disjointness.
- The sum of their contributions is $3^{13}$.

For the forward implication, select the least admissible depth for each lift and retain a single representative of each resulting class. For the reverse implication, containment and the equality of cardinalities give exact coverage.

In the grid the admissible depth is $t=\max(6,b+1+j)$, where the modulus of the root test is $3^{b+1+j}$. The bounds $b\le13$ and $j\le5$ ensure that $t\le19$.

## H2. Cover three digits of prescribed sum

The [second lemma](proofs/oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H2.lean) works with any three predicates on the digits $0,1,2$. Fix $d$ modulo 3. Every triple of digits with sum $d$ modulo 3 has a successful component if and only if one of two patterns occurs, allowing cyclic permutation of the predicates.

1. All three digits succeed in a single row.
2. The first row succeeds outside a digit $i$, the second succeeds outside a digit $j$, and the third succeeds at $d-i-j$ modulo 3.

For necessity, assume each row has a failing digit. If two rows each have two different failing digits, their pairwise sums realize all residues modulo 3. Combining two of them with a failing digit of the third row contradicts coverage. Thus two rows each fail at just one digit. Choosing both of those digits forces the remaining successful digit.

## H3. Apply the two lemmas to the grid

For each root, write its six-digit prefix as $A+243i$, $B+243j$ or $C+243k$, with $A,B,C<243$. Their residues modulo three are $0,1,2$ respectively. The only dependence of the common data on $i,j,k$ is through $d=(i+j+k)\bmod 3$. Modulo 243 the normalized sum after division by three is

$$
\frac{A+B+C}{3}+81d.
$$

The doubled sum of pairwise products reduces to $2(AB+AC+BC)$. This precision suffices because the coefficient tests use at most five ternary digits. The full selected root still appears in its own congruence.

In the Lean statement, $P$ is the local test with a specified depth, $G$ asserts the disjoint coverage of a prefix and $K$ chooses one of the two patterns from H2. The 95 coefficient codes use exactly the [earlier encoding](../../README.md). The $3^{15}$ triples of six-digit prefixes are now organized into $3^{13}$ groups, each with nine possible triples of final digits. For each group the test requires either three or five positive prefix checks. A successful prefix may still use many residue classes.

The two implications are checked independently of any assertion of platform acceptance. The proof of H3 starts with the existing 15,104 verified tiles and uses the forward directions of H1 and H2. The reduction uses the reverse directions. This change in the mathematical description does not by itself compress the original Lean data or remove the need to replay it.

## Reproduction

Use the [parent environment](../../../README.md#reproduction) and run from the repository root.

```sh
python -B left-to-solve/refinement/roots/packing/replay_packing.py --fetch --sources-only
python -B left-to-solve/refinement/roots/packing/replay_packing.py --fetch --steps-only
python -B left-to-solve/refinement/roots/packing/replay_packing.py --fetch --full --jobs 4
```

- `--sources-only` checks [source digests](inputs.json), all earlier assemblies and the proof bodies in the combined file. The two occurrences of `OMA.solution` become `PollockPacking.step1` and `PollockPacking.step2`. The previous proof of the one-prefix property is called `PollockPacking.byTiles` here.
- `--steps-only` builds the statement and reduction modules, then runs the OMA guard and axiom audit on the new reduction and its first two steps. It also compiles the converse and checks the equivalence between the old and new grid assertions without loading any tiles. This equivalence leaves the grid itself to the full replay.
- `--full` also builds the grid, checks the equivalence on the actual domain and verifies both catalogue statements. It ends with `PASS disjoint classes, the three-root step, H3 and both catalogue statements`.

For offline input, replace `--fetch` with `--oma PATH` pointing to the [pinned upstream files](../../../inputs.json). Dependency paths and cache settings are described in the [direct replay instructions](../../../README.md#reproduction).

Chen Yanxi (`yxchen-leo`) prepared this proof with OpenAI Codex (`gpt-6.3-astra`). The [original attributions](../../../README.md#attribution) apply.
