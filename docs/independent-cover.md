# A third verification of the covering lemma

Chen Yanxi · 18 December 2026 · Companion to the [v1.1.0 preprint](https://github.com/yxchen-leo/pollock-octahedral-conjecture/releases/tag/v1.1.0)

[Source](../computations/independent/) · [Totals](../verification/independent/verified.json) · [All strip logs](../verification/independent/strips.txt)

The first two traversals in the paper share geometric routines and local tables. This additional check starts at the integer statement [`Octahedral.H3`](../lean/OctahedralLarge.lean) and reimplements both parts. It derives the coefficient lists from that statement, uses a different set of local variables, and counts the covered area separately for every derivative class. The common mathematical inputs include the grid, symmetric pairs, the list of 95 forms and their required tests. All three computations were carried out within the same project with assistance from OpenAI Codex (`gpt-6.3-astra`). External peer review is still needed. The calculation supplies mathematical evidence for `H3` outside Lean. The two premises in [Solution.lean](../lean/Solution.lean) are unchanged. The later [Lean extension](../lean/Extension/README.md) treats these inputs separately. Its search reuses the table generator and portions of the geometry code here. Its kernel checker uses a different root traversal and takes no row log as an assumption.

## Reproduce it

Use Python 3.10 or newer with assertions enabled. For C use GCC or Clang on a 64-bit machine with signed 128-bit arithmetic and overflow traps. Start in the repository root.

~~~sh
python -B computations/independent/review.py --no-cc
python -B computations/independent/review.py --cc clang
python -B computations/independent/review.py --cc clang --jobs 4 --recompute independent-run
~~~

1. The first command regenerates the local tables and checks them by a second method. It parses all 118 strip logs, checks the SHA-256 records and the areas, and recomputes the totals.
2. The second command adds tests of the C arithmetic against exact integers. Either of the first two commands can finish without traversing the entire domain.
3. The last command runs the full covering computation, requires a fresh directory and checks the output against all recorded digests. Replace `clang` with the path to a compiler if needed. The run here used Clang 22.1.4 via `leanc`, `-O3 -ftrapv`, Python 3.13.13 and seven concurrent strips. Retain `independent-run/logs/` to inspect the individual rows. The main repository workflow checks tracked hashes. It does not perform this long calculation.

## Reconstruct the local predicate

Write $F_g(X)=\sum_i g_iX_i^2$. From the 95 coefficient triples $g$ in `H3`, [independent.py](../computations/independent/independent.py) generates trial triples $f$ by taking $h\mid62208$, $h\le648$ and choosing square divisors $b_i^2\mid hg_i$. Sort the three quotients. Keep primitive triples with largest entry at most 240 and at most 36 times the smallest entry. The permutation is retained with the substitution. Removing proposals, including those dominated by another, can only reduce the coverage available. The result contains 1,322 triples $f$ and 1,493 choices of common witnesses. No input from `forms1.json` or `forms2.json` is used.

For $p=2,3,5$ put $D_p=4096,2187,125$ respectively. Form the ordinary integer product

$$
 \prod_{a\in g} \left(\sum_{u\in\{a i^2\bmod D_p:\,0\le i<D_p\}} 2^{32u}\right),
$$

with one factor per coordinate, counting repeated coefficients separately. Each base-$2^{32}$ digit counts triples with a prescribed sum of exponents. The first two exponents determine the third, so every digit is at most $D_p^2<2^{32}$ and no carry occurs. Reduce the occupied exponents modulo $D_p$ and multiply them by $h$. The resulting set is the image of $hF_g$ modulo $D_p$.

At precision $(\lambda,\mu,1)$ the new sufficient test is

$$
 \exists(h,g)\ \forall p\in\{2,3,5\}\ \forall u\pmod {D_p},
 \quad u\equiv r_p\pmod{p^{k_p}}\ \Longrightarrow\
 u\in hF_g((\mathbb Z/D_p\mathbb Z)^3),
 \qquad (k_2,k_3,k_5)=(\lambda,\mu,1).
$$

The common witness is fixed before all higher digits at two and three. This implies the test in the paper regardless of whether the converse holds. At two the levels $0,\ldots,8$ have a total of 511 classes. The corresponding number at three for levels $0,\ldots,5$ is 364. The five possible residues at five are recorded as bits. The code shares identical rows.

[The separate audit](../computations/independent/audit_profiles.py) checks every substitution and every table entry. Multiplication by a unit square preserves the set of partial sums of squares. Given one representative $x$ per orbit of partial sums, add every new square $y$ and take the orbits of $x+y$. Indeed, $u^2 x+y=u^2(x+u^{-2}y)$ and $u^{-2}y$ is again an available term. The resulting 44, 15 and 7 orbits of residue classes at the three moduli include the zero class. Comparing whole rows in parallel checks $1322\cdot511\cdot364\cdot5=1,229,486,440$ Boolean entries. See the [audit](../verification/independent/local-audit.json).

## Check the corners in integer coordinates

Throughout the remainder $R=2^{25}$. Use $s,X,E$ for the last three inputs of `H3` and reserve $S=Rs$ for the rescaled parameter. In the notation of the paper set $D=\sum f_i^3$, $U=\sum f_i$, $a=\min f_i$. Take $v=2^d$ with $0\le d\le25$, $q=3^b$ with $0\le b\le13$ and use candidates

$$
 w=Rq/v,\qquad J=Rj/v,\qquad j\equiv2U\pmod4.
$$

For the half-open integer box $[y_0,y_1)\times[z_0,z_1)$ the [C program](../computations/independent/verify_independent.c) uses a monotone search in the displacement of $J$. It then checks the following inequalities at both relevant extremes of the retained range $J_{\min}\le J\le J_{\max}$.

$$
\begin{aligned}
 &z_1\le J_{\min}\le J_{\max}\le y_0+z_0,
 \qquad w\max f_i\le122683392,\qquad w\mid R3^{13},\\
 &(y_0+z_1-J_{\min})^3+2Dw^3+2^{29}\le y_0^3,\\
 &y_1^3\le (y_1+z_0-J_{\max})^3+(2D+6a^3)w^3.
\end{aligned}
$$

To see sufficiency, let $c=y+z-J$. Then $0\le c$ and $c+1\le y$. The difference $y^3-(c+1)^3$ is nondecreasing in $y,J$ and nonincreasing in $z$. Its minimum is at $y_0,z_1-1,J_{\min}$. The analogous difference $(y+1)^3-(c+1)^3$ has its maximum at $y_1-1,z_0,J_{\max}$. The actual choice of $j$ can therefore depend on the input residues and any range endpoint rejected by the initial search is harmless.

## Recompute the congruence

Divide the difference of the two sides of the `H3` congruence, omitting $12wr$, by $12w$. The result is $M$ given by

$$
 12qM=-24vE+j(1+6X^2)-2Uq
       -6Xj^2 S/v+2(j^3-2Dq^3) S^2/v^2 .
$$

The only possible denominator primes are two and three. Once $M$ is integral the required $r$ is its least residue modulo 311040, also when $M<0$.

**At two.** A given box test knows $A=1+6X^2\bmod 2^{i+1}$ for $i=6$ or $8$. Since $s$ and $j$ are even, reduction after division by four gives

$$
  M\equiv\frac{jA-2Uq}{4}(3q)^{-1}\pmod{2^\lambda},
  \qquad \lambda=\min(i,d+1,27-d).
$$

Indeed $jA-2Uq$ is divisible by four. The first term after division is divisible by $2^{d+1}$. In the last two terms $2^{26-d}$ divides $S/v$, and $52-2d\ge27-d$. The result remains unchanged if $A$ is increased by any multiple of $2^{i+1}$.

**At five.** A simultaneous change of sign in $S,X$ leaves the polynomial unchanged. Use the unique sign giving $S=1$ or $2$ modulo five. The program evaluates the displayed formula at all $5\cdot5\cdot2=50$ states of $(E,X,S)$ and divides by $12q$ in the field. A five-bit table entry thus determines a 50-bit set of covered states.

**At three.** Choose the signs independently of the calculation at five, so $S=1+3t$. Put $\Delta=j^3-2Dq^3$. Expand the same formula as

$$
qM=\frac{(j-2Uq)v^2+2\Delta}{12v^2}
       -2vE+\frac j2 X^2-\frac{j^2}{2v}XS
       +\frac{\Delta}{2v^2}t(2+3t).
$$

The numerator of the first fraction vanishes modulo three since $x^3\equiv x\pmod3$ and $v^2\equiv1\pmod3$. All coefficients are integral at three. Thus $E,X,t$ modulo $3^k$ determine $qM$ modulo $3^k$. For a candidate with $b\le k\le b+5$ the traversal checks $q\mid(qM\bmod3^k)$ and uses the quotient modulo $3^{k-b}$. The formulas use $M$ directly at both odd primes. They do not use the paper's normalized target $M/S^2$.

## Exhaustion and diagnostics

At depth $k$ the procedure `cover` retains the 5-states that have yet to pass. It tries old candidates from the last five levels. When $k=b$ it can introduce candidates of exponent $b$, with the allowed $j$ found by a modular filter. For this filter put

$$
   G(Y)=-24E+Y(1+6X^2)-6XSY^2+2S^2Y^3.
$$

All three classes are roots modulo three. A root $r_0$ modulo $3^i$ lifts to $r_0-G(r_0)\bmod 3^{i+1}$ since $G'\equiv1\pmod3$. The filter tries the classes $j\equiv v r_0+2Uq\bmod 3q$ for the three roots modulo $3q$. When $b>0$, expand $vG(j/v)$ at $r_0$ and subtract $2Uq+4Dq^3 S^2/v^2$ to obtain the numerator $12qM$ modulo $3q$. At $b=0$ the three classes include every shift. The filter improves speed. Soundness uses a separate divisibility test of the evaluated polynomial, so even an incomplete list of shifts would suffice.

A cached list uses the current box, derivative class, exponent $b$ and exact root. The three slot indices at a given depth differ modulo three. The lists depend on the lower digits of the odd-prime input only through the root. On return from a deeper recursive call that level's lists are therefore still valid. For every removal the computed mask supplies a witness for every completion at higher digits. A node with any surviving state must check all 27 choices of the next digits of $(E,X,t)$. A survivor at depth 18 or a work limit gives failure for that box test.

A strip starts with all 44 possible values of $1+6X^2\bmod512$, grouped by residue modulo 128. Up to level 9 a failed test subdivides the box, except that at level 9 the failed coarse classes are first split into their actual lifts on the same box. Thereafter splitting always keeps those full classes. Each subdivision is a disjoint partition into four half-open squares with integer boundaries.

| Level | Coarse tests | Coarse passes | Refined tests | Refined passes |
| --- | ---: | ---: | ---: | ---: |
| 6 | 724,992 | 545,435 | 0 | 0 |
| 7 | 718,228 | 514,463 | 0 | 0 |
| 8 | 815,060 | 645,639 | 0 | 0 |
| 9 | 677,684 | 677,468 | 472 | 438 |
| 10 | 0 | 0 | 136 | 131 |
| 11 | 0 | 0 | 20 | 15 |
| 12 | 0 | 0 | 20 | 16 |
| 13 | 0 | 0 | 16 | 11 |
| 14 | 0 | 0 | 20 | 16 |
| 15 | 0 | 0 | 16 | 14 |
| 16 | 0 | 0 | 8 | 8 |

Of 2,936,672 box tests, 2,383,654 passed directly. The 526,289 budget stops are included among the unsuccessful tests and require refinement. The tree visited 10,299,972,980 nodes. For each of the 44 derivative classes the disjoint covered area is exactly

$$
(122683392-60817408)\,268435456=16,607,023,625,928,704.
$$

This covers all integer inputs of `H3`. The [strip log](../verification/independent/strips.txt) gives the strip, its endpoints, test counts, passes, budget stops, maximum bucket size and number still open. The following records give area by derivative class, level counts and counts of calls, nodes reaching the branching decision, and cached test constructions at each depth. The [driver](../computations/independent/run_independent.py) checks the area, subbox counts, return codes and recorded hashes.

For an additional test, [probe.py](../computations/independent/probe.py) solves the original congruence for $E$ and evaluates the full integer quotient in Python. The [C test driver](../computations/independent/probe.c) evaluates the modular routines on the corresponding states. Of 69,888 cases, 18,374 reached a nonzero local row. The comparison covers all 2,184 triples $(b,d,k-b)$, both signs at each odd prime and all 50 states at five. The [test record](../verification/independent/probe.json) identifies the exact stream. The finite proof uses the exhaustive traversal above.

All shifts and geometric endpoints are bounded by $12R$, the centres by $122683392$, and $q<1,600,000$. The integer cubic expressions and the numerator involving $\Delta$ fit comfortably below $2^{100}$ in magnitude. The polynomial evaluations reduce the four arguments and coefficients modulo powers of three no larger than $3^{18}$, so their sum of products fits in a signed 64-bit integer. The compiled run traps signed overflow and rejects a failed bound, divisibility check, exhausted storage or uncovered input. The work limits only cause additional subdivisions.
