# Reducing the residual Pollock grid

This is a second proof of the residual step H3.R1.H4 in [the parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/334381). It uses the same independently checkable tiles as [the direct route](../GridToResidual.lean). Here the argument reads the geometric and modular witnesses out of the tiles. It fixes the quadratic form and its substitution before recovering the final quotient residue.

The reduction and the first three steps are written for the single-file format of Left to Solve. The parent has to be on upstream main before a dependent step can be submitted. The links here identify Lean sources. Platform acceptance, priority and peer review are separate questions.

| File | Mathematical claim |
| --- | --- |
| [Reduction](reductions/oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.lean) | The four inputs imply H3.R1.H4, with the original exclusions and bounds. |
| [H1](proofs/oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H1.lean) | Reduce the scale modulo $5\cdot3^{19}$ and the other two parameters modulo $5\cdot3^{18}$. Choose signs independently at 3 and 5. |
| [H2](proofs/oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H2.lean) | At 2 use just $D=X^2\bmod 256$, which has 44 possible values. Combine the congruences and obtain the full quotient residue modulo 311040, even when the quotient is negative. |
| [H3](proofs/oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H3.lean) | Transfer a local test at depth $d$ to any compatible residue at a greater depth. Above the cutoff, keep the parity of the valuation and scale all three variables by the same prime power. |
| [H4 and final theorems](Grid.lean) | For each remaining input, extract a single form and substitution whose local tests work at all three primes. Compose the reductions to prove both original catalogue statements. |

The finite list in H4 uses $145(49A+B)+C$ with $B<49$ and $C<145$. The reduction proves that each such code decodes to one of the original 95 triples. The grid argument establishes the reverse implication. At three the normalization multiplies a residue class by a unit square. The proof transports all its lifts together, preserving the selected substitution.

The smaller input set and the uniform substitution are mathematical properties of the new reduction. The full replay still reads the 15,104 tiles of the original certificate. The final grid argument requires multiple modules and is outside the ordinary single-file submission format.

## Reproduce the checks

Use the [parent environment and dependencies](../README.md#reproduction). From the repository root, run the desired command.

```sh
python -B left-to-solve/refinement/replay_refinement.py --fetch --sources-only
python -B left-to-solve/refinement/replay_refinement.py --fetch --steps-only
python -B left-to-solve/refinement/replay_refinement.py --fetch --full --jobs 4
```

- `--sources-only` verifies the [pinned hashes](inputs.json), the original assembly and the three step proofs included in [Grid.lean](Grid.lean). Their shared name `OMA.solution` changes to `PollockFixed.proof1`, `proof2` and `proof3` respectively.
- `--steps-only` checks the new reduction and its first three steps in Lean. The fourth step is still required in this mode.
- `--full` includes the original assembly and rebuilds the certificates. It audits the reduction, all four steps, the residual, H3 and both statements with the pinned OMA guard. The final line is `PASS uniform grid, residual, H3 and both catalogue statements`. Expect a long computation and several gigabytes of temporary files.
- For offline inputs, replace `--fetch` with `--oma PATH` pointing to the eight [pinned upstream files](../inputs.json). The options for custom Mathlib paths and a cache of proof sources are the same as in the [direct route](../README.md#reproduction).

Chen Yanxi (`yxchen-leo`) prepared this refinement with OpenAI Codex (`gpt-6.3-astra`). The [original attributions](../README.md#attribution) also apply.
