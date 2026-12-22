# A finite covering proof of Pollock's octahedral number conjecture

**Chen Yanxi · Working revision after v1.1.0**

[Paper](output/pdf/PollockOctahedral.pdf) · [Theorem map](docs/theorem-map.md) · [Lean proof](lean/Extension/Complete.lean) · [Replay](docs/lean-bridge.md) · [Numerical checks](docs/reproduction.md) · [Previous release](https://github.com/yxchen-leo/pollock-octahedral-conjecture/releases/tag/v1.1.0)

Let $P(x)=x(2x^2+1)/3$ for nonnegative integers $x$. Repetition is allowed.

> Every nonnegative integer is a sum of seven values of $P$. For every integer $n\geq251$ all seven indices can be chosen positive. Both bounds are sharp.

Removing or adding zeros gives the [equivalent formulation](lean/Extension/PaperSums.lean) with at most seven positive summands. Zero corresponds to the empty sum. The only positive terms at most 17 are 1 and 6, and 17 requires all seven terms. Exactly [85 positive integers](verification/exceptions.json) lack a representation by seven positive terms. The largest is 250.

[OEIS A282349](https://oeis.org/A282349) counts ordered representations. Coefficient positivity and the seven-term assertion are equivalent. The same assertion appears in a comment on [A131280](https://oeis.org/A131280), whose sequence concerns exactly four positive summands.

## The formal proof

**Full proof checked locally in Lean 4.33.1.** The [final theorems](lean/Extension/Complete.lean) prove the conjecture and both sharp bounds without regularity or coverage hypotheses. The [grid records](verification/grid-checks.tsv) cover all 15,104 tiles. The [additional check](verification/grid-fresh.tsv) replays all 118 batches from an empty environment. The [final log](verification/lean-final.log) gives the axiom reports and the 16 type comparisons. The [original v1.1.0 implications](lean/Solution.lean) remain unchanged.

Start with `Octahedral.Complete.at_most_seven` for the original conjecture. The two declarations matching the paper are `Octahedral.Complete.manuscript_main` for Theorem 1.1 and `Octahedral.Complete.manuscript_cover` for Lemma 4.1. The [separate specifications](lean/Extension/CompleteSpec.lean) give the exact types of the 16 final results. The [mathematical comparison](scripts/PaperAlignment.lean) checks all 17 numbered statements, definitions and examples. An [independent statement](scripts/PolynomialStatement.lean) uses only Lean’s base library and the equation $3n=\sum_i(2x_i^3+x_i)$. Its [proof](scripts/PolynomialCheck.lean) checks both bounds and every exception.

| Part | Argument | Lean sources |
| --- | --- | --- |
| Finite range | Five intervals of four-sums yield a shifted five-sum interval. Two further extensions reach $1475643280855662681412611$, beyond $2^{80}$. | [Four-sum proof](lean/FourBands.lean) · [Intervals and endpoints](lean/Extension/PaperFinite.lean) |
| Regularity | The local tests use a common scaled regular form at 2, 3 and 5. The proof covers all 102 entries of Table I of Jones and Pall, of which 95 enter the cover. | [All 102 forms](docs/regularity.md) · [Regularity](lean/Extension/JonesPallProof.lean) · [Table I](lean/Extension/JonesPallTable.lean) · [Local criterion](lean/Extension/PaperInputs.lean) |
| Finite cover | Integer corner bounds and congruences select three centres and a free term. A kernel computation checks 15,104 tiles, all 44 derivative residues and 50 states at five. | [Checker](lean/Extension/GridEngine.lean) · [Soundness](lean/Extension/GridSound.lean) · [Vector statement](lean/Extension/PaperCover.lean) |
| Large range | Three symmetric pairs convert the ternary representation to positive indices for every $n\geq2^{80}$. The ranges overlap. | [Construction](lean/OctahedralLarge.lean) · [Final statements](lean/Extension/Complete.lean) |

With the [pinned dependencies prepared](docs/lean-bridge.md), run the full verifier from the repository root.

```sh
python -B lean/Extension/check.py --full --jobs 4
```

The full verification is a long computation. To repeat the extra fresh replays as well, add `--grid-report local-grid.tsv --fresh-batches local-fresh.tsv` with two new paths. For a small sample, `python -B lean/Extension/check.py --piece 263` verifies eight tiles without Mathlib. Omitting `--full` checks the general arguments, the finite range and the statement comparisons for the paper, leaving the grid data and the final instantiation to the full run. See the [module guide](lean/Extension/README.md) for the dependency structure and [verification records](verification/README.md) for the evidence.

## Additional numerical checks

The [direct and grouped C traversals](paper/sections/07-algorithm.tex) both start with 724,992 cell and residue-class pairs. They leave 2,029 cases for refinement and account for all 4,576 lifts. They share the geometric tests and table data. A [third implementation](docs/independent-cover.md) regenerates the substitutions and tables from the 95 forms. It completed 2,936,672 box tests with zero cases left. None of these numerical logs is a premise of the Lean checker.

## Check one example first

At $n=2^{80}$ the seven indices may be taken to be

$$
67108864,\quad18296747,\quad82366549,\quad33381279,\quad67282017,\quad67108846,\quad67108882.
$$

The following commands require only Python 3.10 or newer. Run them from the repository root.

```sh
python -B scripts/check_interfaces.py
python -B scripts/check_paper_map.py
python -B scripts/check_gram.py
python -B scripts/check_regularity.py
python -B scripts/check_witness.py verification/threshold.json
python -B scripts/witness.py --n 1208925819614629174706177 --out example.json
python -B scripts/check_witness.py example.json
```

The last two commands treat $2^{80}+1$. The search produces the three centres, a regular ternary target and 50 modular witnesses. The separate checker verifies these data by substitution. The existence of integral ternary coordinates then uses the [regularity theorem](lean/Extension/JonesPallProof.lean). At $2^{80}$ the manuscript also gives the integral coordinates explicitly.

## Recompute the numerical records

To check the five intervals of four-sums and the entire finite range with Python alone, run `python -B scripts/check_bands.py`. For a quick record audit, run `python -B scripts/check_records.py`. To recompute both ranges with GCC or Clang supporting signed 128-bit integers, use the following command. Choose a new output directory.

```sh
python -B scripts/verify_all.py --jobs 4 --out results
```

The full cover takes substantially longer than checking the records. The [automated checks](.github/workflows/verify.yml) cover hashes, the statement index, recorded replays, Gram matrices, numerical records, example tests, finite sums, local tables and the TeX archive. Full cover recomputation and the Lean replay have separate instructions.

## Read and audit

- [Section 9](paper/sections/09-kernel.tex) explains the formal argument. The [proof audit](docs/proof-audit.md) and [Lean guide](docs/lean-bridge.md) describe the assumptions and scope of each check.
- [Computations](computations/README.md) maps the algorithms to the files. [Verification records](verification/README.md) explains the saved logs and how to check them.
- [Prior work](docs/prior-art.md) and [contributions](docs/contributions.md) identify previous arguments, the platform reductions and source reuse and assistance by OpenAI Codex.
- [TeX manuscript](paper/main.tex), [citation metadata](CITATION.cff), [BibTeX](citation.bib) and [version history](HISTORY.md) support citation and further review. The tagged citations refer to the released version.

The original software is licensed under [Apache-2.0](LICENSE). The paper, its TeX sources and PDF are © 2026 Chen Yanxi. All rights reserved. See [NOTICE](NOTICE) for scope and credits.
