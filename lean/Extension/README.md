# Lean modules for the Pollock proof

Follow [the reproduction guide](../../docs/lean-bridge.md) for the toolchain, command line and verification status. All names here omit the prefix `Octahedral.`. The [manuscript index](../../docs/theorem-map.md) goes in the reverse direction from the paper to the code.

| Start here | What the file does |
| --- | --- |
| [Complete.lean](Complete.lean) | Applies the two large inputs to the original implications and exports the 16 final results. |
| [CompleteSpec.lean](CompleteSpec.lean) | Specifies their types without importing the final proof or any generated grid theorem. |
| [JonesPallProof.lean](JonesPallProof.lean) | Supplies `JonesPall` and `H2`. The 14 base cases each have a named theorem. |
| [PaperSums.lean](PaperSums.lean) | Removes or adds zeros, proves the signed ternary criterion and checks the list of 85 exceptions. |
| [PaperLocal.lean](PaperLocal.lean) | Proves the denominator bound, the inverse modulo powers of two, the integrality test at three and the odd-prime coordinates. |
| [PaperTraversal.lean](PaperTraversal.lean) | Relates rational tests to the integer filter. Proves the digit update, the new candidate test and the grouping of all 27 children. |
| [PaperCover.lean](PaperCover.lean) | States the cover on vectors, relates it to the computational witness and derives `H3`. |
| [GridSound.lean](GridSound.lean) | Converts an exhaustive list of checked tiles into witnesses, including for unbounded modular parameters. |
| [PaperAlignment.lean](../../scripts/PaperAlignment.lean) | Checks a separate transcription of all 17 numbered items in the paper. |
| [PolynomialStatement.lean](../../scripts/PolynomialStatement.lean) | Gives the main result and the 85 exceptions using only `Init`. [PolynomialCheck.lean](../../scripts/PolynomialCheck.lean) proves it from the final results. |
| [check.py](check.py) | Builds from source, checks types and axioms and invokes Lean's replay checker. Use `--full` for the generated data and final results. |

The original [Solution.lean](../Solution.lean) and [Challenge.lean](../Challenge.lean) are unchanged. The [earlier reduction](ReducedResults.lean) is also retained. Its `inputs_iff` identifies `Transfer.Remaining` and `Cover.Remaining` as sufficient and necessary for the conjunction of the original two premises. The new arguments prove the regularity input and address the cover by checking the entire grid directly.

## Regularity of ternary forms

[ThreeRegular.lean](ThreeRegular.lean) uses the Gauss–Legendre three-square theorem. The obstruction $4^a(8b+7)$ already fails modulo $8\cdot4^a$. This gives the first row without assuming any regularity theorem.

[LatticeTransfer.lean](LatticeTransfer.lean) proves a general transfer rule. For a target form $F$ and a source form $G$, an integral matrix $B$ satisfies $G(Bx)=kF(x)$. If $F$ represents $n$ modulo every positive modulus, regularity of $G$ gives an integral solution of $G(y)=kn$. The reverse matrices satisfy $kF(My)=d^2G(y)$. The finite grid test checks that some such $M$ has all three coordinates of $My$ divisible by $d$ for every relevant residue class. Taking absolute values after division yields the natural coordinates required by the original definition. The residue mask is allowed to overestimate the possible values of $kF$, and every actual residue must be covered. The [matrix data](RegularTable.lean) use 80 forward matrices and 132 reverse matrices.

[RegularTable.lean](RegularTable.lean) contains the actual matrices. Its 80 transfer steps are checked using kernel reduction. Including the initial row, 20 rows hold unconditionally. The 61 further transfers depend on the 14 cases below.

`Transfer.jonesPall_iff` checks both directions against the actual 95-entry list. No claim of minimality is made for the 14 rows.

### The last 14 cases

| Forms | Proof |
| --- | --- |
| $(1,24,72)$, $(8,9,24)$, $(1,5,25)$ | The residue-dependent [transfer rule](SplitTransfer.lean) and the [finite branch data](SplitRows.lean). |
| $(1,4,36)$ | A [descent for the binary part](BinaryDescent.lean) makes a representation primitive at 3. A [change of two coordinates](Form436.lean) handles the remaining residue. |
| $(1,1,16)$, $(1,2,32)$, $(1,8,64)$ | [Integral rotations](IntegralRotations.lean), [parity and congruence tests](RotationParity.lean) and [case splits](FormsEight.lean). |
| $(1,6,16)$, $(1,1,24)$, $(1,3,36)$, $(1,48,144)$ | Transfers from $(1,1,3)$ in [ThreeBases](ThreeBases.lean) and [FormsThree](FormsThree.lean). |
| $(5,8,40)$, $(1,5,40)$ | Transfers from $(1,2,5)$ via $(1,5,10)$ in [ThreeBases](ThreeBases.lean). |
| $(1,40,120)$ | Transfers from $(1,3,10)$ via $(2,5,15)$ and $(1,10,30)$ in [ThreeBases](ThreeBases.lean). |

For the rotations, [AuxiliaryPrime](AuxiliaryPrime.lean) supplies a prime. [QuaternionOrder](QuaternionOrder.lean), [QuaternionShort](QuaternionShort.lean) and [QuaternionDivisor](QuaternionDivisor.lean) give a norm descent. The [Hamilton](HamiltonDivisor.lean) and [Eisenstein](EisensteinDivisor.lean) conversions account for integrality in the required lattices.

The three starting forms have determinants 3, 10 and 30. The [local restrictions](SmallLocal.lean), [square descent](SmallScale.lean) and [prime choices](SmallCandidates.lean) enter the [Gram matrix construction](SmallMatrix.lean). [Reduction](GramReduce.lean) and a [determinant bound](GramBound.lean) make the [classification check](GramClassify.lean) finite. Additional [residue tests](GramMarkers.lean) distinguish forms of the same determinant. The case of [determinant 21](SevenRegular.lean) gives the additional starting form needed to verify [all 102 entries](JonesPallTable.lean). This argument concerns the specified list, without a classification claim about all regular forms.

[PadicBridge](PadicBridge.lean) proves the equivalence between solutions modulo all prime powers and solutions in the $p$-adic integers using compactness. [PaperRegular](PaperRegular.lean) combines it with the Chinese remainder theorem. [PaperInputs](PaperInputs.lean) spells out the three precision tests with one common compatible substitution.

## Covering and local calculations

* [LocalProfiles.lean](LocalProfiles.lean) proves the bounded-witness characterization, refinement and square-unit invariance of the all-lifts test. It proves the mixed-witness counterexample for $(4,6,9)$ in Section 3.
* [CoverLocal.lean](CoverLocal.lean) treats the forms $(1,1,i)$ used in the new bands. The quotient lemma allows a negative difference. The choice of one common form works at all three primes.
* [CoverBands.lean](CoverBands.lean) verifies the corner inequalities for an interval of shifts. It proves the modular tests for the families in `Family`, as well as `point_of_covered` and `positive_of_covered`. The latter constructs the positive seven-term representation for the normalized data directly.
* The example `Cover.rectangle` covers $93177894\le y<99207206$ and $41039834\le z<78697660$ for all $X,E$ and every $S$ nonzero modulo three. This gives 227050782195712 pairs out of 16607023625928704 in the original grid. The rectangle is one example within the general bands. Its area is neither a count of represented integers nor a count of the full union.
* [CoverPeriod.lean](CoverPeriod.lean) proves that every valid witness has $w\mid 3^{13}J$, since the coefficient left after collecting the shift terms is odd. The witness transfers unchanged when each of $S,X,E$ is reduced modulo $12B3^{13}=5950778711040$. This shortens each of the three original ranges by a factor $2^{25}$. The resulting bounds refer to the literal grid in `H3`. They do not measure the cost of the optimized external traversal.
* [CubicFilter.lean](CubicFilter.lean) verifies the counts 12 and 44 for the derivative images, the three initial roots and the unique digit lift of the cubic filter in Section 6.

### Two ways to check a covering argument

[DirectTraversal](DirectTraversal.lean) is the mathematical recursion of Sections 6–7. [DirectRational](DirectRational.lean) derives the signed quotient, [DirectFilter](DirectFilter.lean) proves the equivalence for the shifts and [DirectDigit](DirectDigit.lean) proves the grouped change formula. [DirectTensor](DirectTensor.lean) allows the choice of a common substitution to depend on the completed digits. These results justify the mathematical tests when they pass. A separate [numerical implementation](../../docs/independent-cover.md) also computes the cover.

The formal proof in Section 9 has its own data and tests.

1. [LocalMasks](LocalMasks.lean), [LocalEntry](LocalEntry.lean), [LocalTable](LocalTable.lean) and [GridCatalog](GridCatalog.lean) check the arithmetic and interpretation of the masks, including membership of the chosen regular form. An external program may omit suitable substitutions. Each affirmative decision must have a valid witness.
2. [GridRoots](GridRoots.lean) constructs three simple roots modulo $3^{19}$. [GridCoefficients](GridCoefficients.lean) recovers the reduced coefficients. [GridNormalize](GridNormalize.lean) and [GridArm](GridArm.lean) justify following one root at a time. [GridBranch](GridBranch.lean) and [GridFrame](GridFrame.lean) handle all 27 choices of the next digits.
3. [GridTwo](GridTwo.lean), [GridFive](GridFive.lean) and [GridJoin](GridJoin.lean) combine the local conditions at the correct scales. [GridRoll](GridRoll.lean), [GridLanes](GridLanes.lean) and [GridPacked](GridPacked.lean) prove that the packed computations give the geometric and dyadic tests for each square. The [assessment](GridAssess.lean) then gives a genuine witness for every requested bit.
4. [GridStates](GridStates.lean) and [GridExhaust](GridExhaust.lean) check the set of states and the subdivision into smaller squares. The [final implication](GridSound.lean) requires every tile from 0 through 15,103. Its vector form [Paper.FiniteCover](PaperCover.lean) retains the minimum, the coefficient bound and the permitted reordering.
5. The [C search](grid/search.c) proposes choices. [packets.py](grid/packets.py) encodes them as numerals. [pieces.py](grid/pieces.py) emits ordinary Lean terms and [assemble.py](grid/assemble.py) joins proofs with matching interval endpoints. Only kernel-checked applications of [GridEngine](GridEngine.lean) and its soundness theorems contribute to the conclusion. The [final audit](CompleteAudit.lean) checks dependencies and the [comparator](grid/Compare.lean) checks expression equality.

## Other statements

[SmallTable.lean](SmallTable.lean) proves the six counts and largest omissions in Table 1 by checking exact bitsets up to 16383 and a strict ordering of each list. The empty case has no largest omission. [OctahedralSeries.lean](OctahedralSeries.lean) identifies the support of every power of the octahedral generating series over the naturals. This gives the equivalence with the seven-term statement, unconditional finite coefficient positivity, and a zero coefficient at 17 for the sixth power.

[ReducedResults.lean](ReducedResults.lean) also proves that 17 admits exactly the summand counts at least seven when zeros are allowed. [Complete](Complete.lean) applies the results on optimality after supplying both inputs. [SeriesCount](SeriesCount.lean) proves the counting formula for arbitrary powers of the series. [PaperScale](PaperScale.lean), [PaperRound](PaperRound.lean) and [PaperGeometry](PaperGeometry.lean) justify the real-variable normalization and the directed rounding used in the integer proof.

## Source credit

The five files in [ThreeSquaresLib](ThreeSquaresLib) and their [Apache 2.0 license](ThreeSquaresLib/LICENSE) are copied without changes from Juan Pablo Traverso Gianini's [three-squares-gauss-legendre at commit 783ec66](https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5). The upstream project pins Lean 4.35.0-rc3. Only the source modules are reused and rebuilt here with the Pollock toolchain. No upstream build scripts, compiled objects or challenge definitions are imported.
