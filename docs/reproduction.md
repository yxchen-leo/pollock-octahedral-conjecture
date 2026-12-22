# Reproduce and challenge the argument

Run the commands from the repository root. Python 3.10 or newer is sufficient for the record and single-input checks. Use an ordinary Python interpreter with assertions enabled. The C programs require 32-bit `int`, 64-bit `long long`, 128-bit signed integers and support for `-ftrapv`. GCC and Clang on a 64-bit system are suitable. No Python packages are needed.

The release was checked with Python 3.13.13 on Windows x86-64 using Clang 22.1.4 through the Lean toolchain's `leanc` driver. The driver selects a small C-runtime interface on that toolchain. In a normal C installation use `cc`, `gcc` or `clang`. Pass `--cc` to override the compiler. A nonzero return from the verifier means that the requested verification did not finish successfully.

Sections 1–4 cover the numerical computations from v1.1.0 and the current repository checks. A [third computation](independent-cover.md) has separate sources and logs. Section 5 describes the new Lean formalization and the working manuscript.

## 1. Check the local record

```sh
python -B scripts/verify_release.py
python -B scripts/check_interfaces.py
python -B scripts/check_records.py
```

These checks read the tracked files, compare SHA-256 values, match the list of forms in the code and the Lean definitions, verify small examples, reconstruct the level totals and count the lifts of every pending class. The [manifest](../verification/manifest.json) records the versions and scope. The release checker also verifies the 17 statement links, 33 formula links, four tables, five dependency walks, all generated replay rows and the third traversal's strip records. The Lean commands in Section 5 verify the proofs themselves.

For the first-pass logs, download `row-logs.zip` and `SHA256SUMS.txt` from the [release](https://github.com/yxchen-leo/pollock-octahedral-conjecture/releases/tag/v1.1.0). The release checksum file covers the three downloadable artifacts. The repository's [checksum file](../verification/SHA256SUMS) covers the tracked sources and records. With the row archive in the current directory run

```sh
python -B scripts/check_records.py --archive row-logs.zip
```

This reads the archive without extracting files. It verifies each log against its recorded digest and expands the reported bit masks. These checks establish internal consistency and identify the data being reviewed. The next steps recompute the decisions.

## 2. Inspect one witness

```sh
python -B scripts/check_witness.py verification/threshold.json
python -B scripts/witness.py --n 1208925819614629174706176 --first-b 13 --out other.json
python -B scripts/check_witness.py other.json
python -B scripts/test_witness.py
```

The first command checks the paper's example at $2^{80}$. The next two test a different witness for the same integer, trying $q=3^{13}$ first. To inspect the finite lemma directly, specify the five grid parameters in the order $y,z,s,x,e$.

```sh
python -B scripts/witness.py --grid 60817408 0 2 0 0 --out corner.json
python -B scripts/check_witness.py corner.json
```

The [search](../scripts/witness.py) computes an integer cube root, lifts the free term, solves the actual congruence in the shift, and finds local vectors from lists of square residues. The [checker](../scripts/check_witness.py) independently verifies the rounding inequalities, size and divisibility conditions, diagonal substitution, all 16, 9 and 25 local vectors, and the final quotient when an integer is supplied. It needs only the witness and the list of regular triples. Neither script calls the C traversals.

The JSON field `local` consists of three lists in order $2,3,5$. In each list the coordinates represent, in increasing order, all residues in the indicated class up to the high modulus. The [tests](../scripts/test_witness.py) include 2,053 instances, among them every exponent $0\leq b\leq13$ at the threshold. Ten intentionally changed examples are rejected. These tests help expose errors in the formulas. Coverage of all integers uses the exhaustive calculation below.

## 3. Recompute the finite intervals and local tables

```sh
python -B scripts/verify_all.py --part short
```

This runs four finite-sum programs in C, checks the [four-sum bands](four-sum-bands.md) with Python integers and reconstructs the two local tables by different methods. For just the interval argument without a C compiler, run `python -B scripts/check_bands.py`. Expect 8,989,695 and 176,145,788 checked table entries. The script compares its outputs to the saved records. To run one part at a time, use `--part finite` or `--part tables`.

## 4. Recompute the cover

Choose a **new** output directory for each invocation. If `--out` is omitted the intermediate data are temporary. `--jobs` controls the number of simultaneous first-pass rows within one traversal. Both traversals use the same integer geometric bounds and reconstructed tables. Their polynomial evaluation and branching code differ.

```sh
python -B scripts/verify_all.py --part cover --jobs 4 --out coverage
python -B scripts/package_rows.py coverage
python -B scripts/check_records.py --archive build/row-logs.zip
```

The first command is the long calculation. Allow substantial CPU time. It runs the grouped method followed by the direct method and compares each record against the release. The direct traversal alone suffices for the proof of Lemma 4.1. To run it by itself, append `--method direct`. For a single command that also recomputes the finite intervals, omit `--part cover`. To retain separate directories and run each traversal independently, use

```sh
python -B scripts/verify_all.py --part cover --method direct --jobs 4 --out direct-run
python -B scripts/verify_all.py --part cover --method grouped --jobs 4 --out grouped-run
python -B scripts/package_rows.py direct-run --grouped grouped-run
```

The expected transition is 724,992 initial cell-class pairs, then 2,029 pending cases at level 9 and 4,576 refined pairs. Every case is covered by level 16. A resource cutoff sends the affected case to a finer test. No resource cutoff is counted as success. Details are in [the computation guide](../computations/README.md).

## 5. Replay Lean and rebuild the paper

See [the Lean guide](lean-bridge.md) for dependency setup and the distinction between checking the proof of the general implication and checking the entire grid. For the paper use Tectonic or XeLaTeX with the AMS, geometry, mathtools, booktabs, microtype, xcolor and hyperref packages.

```sh
python -B scripts/check_paper_map.py
python -B scripts/check_gram.py --lean
python -B scripts/check_regularity.py
python -B lean/Extension/check.py --full --jobs 4
python -B scripts/build_paper.py
python -B scripts/package_arxiv.py
```

The [regularity index](regularity.md) lists all 102 forms. The [transfer check](../scripts/check_regularity.py) evaluates the matrices on six vectors and enumerates the return classes using the full congruence modulus and denominator. It includes all 14 original cases, the conditional implications with their hypotheses supplied and the seven forms outside the cover.

The [Gram matrix check](../scripts/check_gram.py) derives the local restrictions directly, tests every permitted class for the auxiliary prime construction and enumerates the remaining matrices in Table 4. Its arithmetic uses no generated Lean data. It compares both counts with the Lean declarations. With `--lean` it also runs the separate proof of these counts in [PaperCounts](../scripts/PaperCounts.lean), including a fresh replay. Omitting that flag runs just the Python checks. The last two commands write the rebuilt PDF and the TeX-only archive to `build/`. The packaging script performs no submission. Use `--cached` on the build command to require an existing Tectonic cache. The working PDF uses Tectonic 0.17.0+20260731 with the reproducible timestamp `SOURCE_DATE_EPOCH=1797897600` (22 December 2026, UTC). Version 1.1.0 used `1797552000`. Different engine versions and fonts may change PDF bytes.

## Independent review priorities

1. Check the 102 triples in the transcribed table, including the 95 used by the covering, and verify the high-valuation argument in Lemma 3.4.
2. Trace an actual input through equations (6.4)–(6.9), including division by 3 with one more digit and the loss of precision at 2.
3. Check that a common pair of parameters is required at the three primes, and that the intersection over missing digits is applied in the right order.
4. Inspect the proof that passing a rectangle covers every microcell. Review the modular child enumeration, integer widths and the treatment of exhausted work budgets.
5. Compare the two finite-interval algorithms, in particular truncation and the exact upper endpoints. Review the distinction between the nonnegative and shifted intervals.
6. Inspect the vector form of the finite cover and the [separate transcriptions](../scripts/PaperAlignment.lean). Check that the 27 next-digit triples are exhausted, that a single-root test keeps enough precision, and that every required bit of the grid is covered.
