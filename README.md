# A finite covering proof of Pollock's octahedral number conjecture

**Chen Yanxi · Preprint v1.1.0 · 18 December 2026**

[Read the paper](output/pdf/PollockOctahedral.pdf) · [Download the release](https://github.com/yxchen-leo/pollock-octahedral-conjecture/releases/tag/v1.1.0) · [Reproduce the calculation](docs/reproduction.md) · [Scope of the Lean proofs](docs/lean-bridge.md)

Let $P(x)=x(2x^2+1)/3$ for $x\in\mathbb{Z}_{\geq 0}$. The manuscript gives a computer-assisted proof of the following statement, submitted here for independent scrutiny.

> Every nonnegative integer is a sum of seven values of $P$. For every integer $n\geq251$ all seven indices can be chosen positive. Both bounds are sharp.

Allowing the index zero gives the usual formulation with at most seven summands, recorded in [OEIS A282349](https://oeis.org/A282349). The number $17$ needs seven since its only possible positive terms are $1$ and $6$. Exactly [85 positive integers](verification/exceptions.json) lack a representation with seven positive terms. The largest is $250$.

**Verification status.** The proof combines mathematical arguments, the classical regularity results of Jones and Pall, and two finite computations. The [new finite proof](docs/four-sum-bands.md) verifies both versions in Lean through $1475643280855662681412611$, beyond $2^{80}$. The full-range Lean theorems have two explicit premises, the regularity theorem and the covering lemma. This is a preprint with a partial formalization. Independent review is welcome.

## Why the ranges meet

| Part | Argument | Checkable evidence |
| --- | --- | --- |
| Small integers | Shift the positive terms by one. Two algorithms verify the interval from $14169$ to $2^{38}-1$ of shifted five-sums. Two gap estimates extend it to seven-sums through $1475643280855662681412611$. | [Finite computations](verification/finite.json), [Section 2](paper/sections/02-finite.tex) and [the four-sum proof](lean/FourBands.lean) |
| All $n\geq 2^{80}$ | One free term and three symmetric pairs reduce the problem to a ternary quadratic form. A covering of a bounded grid and local residue classes supplies its coefficients. | [Covering lemma](paper/sections/04-cover.tex), [construction](paper/sections/05-reduction.tex) and [two traversals](paper/sections/07-algorithm.tex) |
| Local to global | The three prime tests must choose the same scaled regular form. A Boolean tensor records the compatible choices. The lift to arbitrary precision is proved in Lean. | [The 95 forms](verification/tables.json), [local tests](paper/sections/03-regular.tex) and [Lean transfer](lean/RegularTransfer.lean) |

Both traversals start with 724,992 cell and residue-class pairs. They leave the same 2,029 cases for refinement. All 4,576 lifts of those cases are accounted for, with zero outstanding. The implementations share the geometric tests and table data. The [reproduction guide](docs/reproduction.md) distinguishes the independent computations from the shared components.

**Additional verification after v1.1.0.** A [third implementation](docs/independent-cover.md) regenerates the allowed substitutions and all local tables from the 95 triples in the Lean statement. It uses new integer geometry routines and a different polynomial at the odd primes. It completed 2,936,672 box tests with zero cases left. The [strip logs](verification/independent/strips.txt) give the area for each of the 44 derivative classes. This is a further external computation in the same project. The paper and Lean theorems at v1.1.0 are unchanged.

## Check one example first

At $n=2^{80}$ the seven indices may be taken to be

$$
67108864,\quad18296747,\quad82366549,\quad33381279,\quad67282017,\quad67108846,\quad67108882.
$$

The following commands require only Python 3.10 or newer. Run them from the repository root.

```sh
python -B scripts/check_interfaces.py
python -B scripts/check_witness.py verification/threshold.json
python -B scripts/witness.py --n 1208925819614629174706177 --out example.json
python -B scripts/check_witness.py example.json
```

The last two commands treat $2^{80}+1$. The search produces the three centres, a regular ternary target and 50 modular witnesses. The separate checker verifies these data by substitution. The existence of integral ternary coordinates then uses the classical regularity theorem. At $2^{80}$ the manuscript also gives the integral coordinates explicitly.

## Reproduce the proof

To check the five intervals of four-sums and the entire finite range with Python alone, run `python -B scripts/check_bands.py`. For a quick record audit, run `python -B scripts/check_records.py`. To recompute both ranges with GCC or Clang supporting signed 128-bit integers, use the following command. Choose a new output directory.

```sh
python -B scripts/verify_all.py --jobs 4 --out results
```

The full cover takes substantially longer than checking the records. The [automated checks](.github/workflows/verify.yml) cover hashes, the numerical records, the example tests, the C and Python finite checks, the local tables and the TeX archive. Full cover recomputation and the Lean replay have separate instructions.

## Read and audit

- [Proof inputs and known limitations](docs/lean-bridge.md) describe the two hypotheses and the unconditional results. [Solution.lean](lean/Solution.lean) gives the exact statements.
- [Computations](computations/README.md) maps the algorithms to the files. [Verification records](verification/README.md) explains the saved logs and how to check them.
- [Prior work](docs/prior-art.md) and [contributions](docs/contributions.md) identify previous arguments, the platform reductions and assistance by OpenAI Codex (`gpt-6.3-astra`).
- [TeX manuscript](paper/main.tex), [citation metadata](CITATION.cff), [BibTeX](citation.bib) and [version history](HISTORY.md) support citation and further review.

The original software is licensed under [Apache-2.0](LICENSE). The paper, its TeX sources and PDF are © 2026 Chen Yanxi. All rights reserved. See [NOTICE](NOTICE) for scope and credits.
