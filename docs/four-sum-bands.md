# A small mask for the finite part of Pollock's problem

[Lean proof](../lean/FourBands.lean) · [Python check](../scripts/check_bands.py) · [Recomputed masks and intervals](../verification/bands.json) · [Paper, Section 8.3](../paper/sections/08-audit.tex)

The goal is a consecutive interval of five **positive** octahedral numbers through $2^{38}+4$. A direct bit for each possible target up to this endpoint would take over 32 GiB. It suffices to keep a set of four-sums with certain long runs of set bits. The largest mask below has 176,067,297 positions, about 21 MiB in packed form. The proof checker uses additional memory for intermediate values and imported libraries.

## Why five intervals suffice

Write $P(i)=i(2i^2+1)/3$. Suppose that every integer in $[L,V]$ is a sum of four positive values of $P$. Each translate by $P(1),\ldots,P(a+1)$ consists of five-sums. Successive left endpoints differ by

$$
P(i+1)-P(i)=2i(i+1)+1\le 2a(a+1)+1.
$$

If $2a(a+1)\le V-L$, these integer intervals leave no gap. Their union is $[L+1,V+P(a+1)]$. This use of the gap argument follows the earlier work credited in [contributions.md](contributions.md).

| First four-sum $L$ | Last four-sum $V$ | $a$ | First five-sum | Last five-sum |
| ---: | ---: | ---: | ---: | ---: |
| 8,111,856 | 8,164,995 | 162 | 8,111,857 | 11,052,214 |
| 8,637,417 | 8,712,978 | 193 | 8,637,418 | 13,580,632 |
| 12,712,735 | 12,855,376 | 266 | 12,712,736 | 25,544,907 |
| 21,193,243 | 21,975,905 | 625 | 21,193,244 | 185,519,031 |
| 65,285,684 | 176,067,296 | 7,442 | 65,285,685 | 275,062,181,315 |

In the last row the bound is exact. The last two translates touch at consecutive integers. The five-sum intervals overlap. In Lean, [checked_five](../lean/OctahedralFinite.lean) gives the initial interval $[14174,8388607]$. Together the statements cover the required interval $[14174,274877906948]$. Removing one from each of the five terms gives the shifted inclusion $[14169,2^{38}-1]$ in the paper.

## What is checked in the kernel

Starting with bit zero set, each layer adds one positive octahedral number. A layer with maximum index $d$ and cutoff $T$ takes the bitwise union of the input mask shifted left by $P(i)$ for $1\le i\le d$, then discards positions at least $T$.

| Layer | $d$ | Exclusive cutoff $T$ | Set bits in the Python check |
| ---: | ---: | ---: | ---: |
| 1 | 300 | 18,000,001 | 299 |
| 2 | 384 | 48,000,000 | 69,521 |
| 3 | 490 | 115,000,000 | 15,142,199 |
| 4 | 641 | 176,067,297 | 176,013,488 |

In the first row $P(300)=18000100$ is discarded. At every stage the invariant `Sound k x` says that a set bit of $x$ is a genuine sum of $k$ positive terms. A missing bit makes no claim. Truncating a partial union at the same cutoff as the final union preserves all retained bits. Every batch shifts the incoming layer, then unions those shifts with its partial output. No extra summand is introduced by taking multiple batches.

Each of the 38 batches is a Lean value with a proof of this invariant. The simplifier supplies a candidate numeral, and kernel conversion checks it against the specified bit operations. The band theorems test only the five runs needed for the argument. The small endpoint calculation with index zero allowed uses its own mask in `nonnegative_five`. None of the formal proofs read an external result file.

## Independent numerical inspection

~~~sh
python -B scripts/check_bands.py
~~~

The script recomputes the masks as ordinary Python integers. It checks the five intervals, the transitions and the final upper endpoint. For the initial five-sum interval it uses only indices $1,\ldots,11$ as the fifth term, applied to the computed four-sums through 8,111,856. For a separate copy of the result, choose a new filename with `--write`. The record stores the SHA-256 of each mask in little-endian order, padded to the indicated bit limit rounded up to a whole byte. No mask file is needed.

The final two extensions use $a=370727$ and $130323942$. They reach $33968660390076092$ and $1475643280855662681412611$, respectively. The exact positive lower endpoint $251$ is supplied by the small seven-sum check. The remaining inputs to the all-integer Lean result are described in the [Lean guide](lean-bridge.md).
