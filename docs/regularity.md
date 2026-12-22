# Regularity of the 102 diagonal forms

For a triple $(a,b,c)$ the quadratic form is $a x^2+b y^2+c z^2$. In [Theorem 3.1](../paper/sections/03-regular.tex#L9), regularity means that every positive integer represented over each ring of prime-adic integers is represented over the integers. [`Paper.jones_pall`](../lean/Extension/PaperRegular.lean#L29) proves this for every entry of the transcribed list. [`Paper.local_iff`](../lean/Extension/PaperRegular.lean#L18) identifies the local condition with congruences modulo every positive integer. Lean names omit the prefix `Octahedral.`.

The covering uses 95 forms. In the original transfer calculation 20 were already established and 61 reduced to cases in a list of 14. The following tables group the 102 forms by proof, beginning with those 14 cases. The final seven rows complete Table I of Jones and Pall. No classification of other forms is needed.

## The fourteen base cases

The second column gives the unconditional theorem. The third column identifies the step used in the proof of the list, as recorded by the [check of compiled proof terms](../verification/lean-paths.log). Some steps have hypotheses. [`Split.remaining_of_bases`](../lean/Extension/ThreeBases.lean#L132) assembles them and [`Mordell.remaining`](../lean/Extension/JonesPallProof.lean#L59) supplies all three starting forms.

| Coefficients | Unconditional theorem | Step used in the construction |
| --- | --- | --- |
| (1, 6, 16) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) | [`Split.via_1_6_16`](../lean/Extension/ThreeBases.lean#L58) |
| (1, 40, 120) | [`Mordell.regular_1_40_120`](../lean/Extension/JonesPallProof.lean#L71) | [`Split.via_1_40_120`](../lean/Extension/ThreeBases.lean#L114) |
| (1, 1, 24) | [`Mordell.regular_1_1_24`](../lean/Extension/JonesPallProof.lean#L74) | [`Split.via_1_1_24`](../lean/Extension/ThreeBases.lean#L28) |
| (5, 8, 40) | [`Mordell.regular_5_8_40`](../lean/Extension/JonesPallProof.lean#L77) | [`Split.via_5_8_40`](../lean/Extension/ThreeBases.lean#L96) |
| (1, 1, 16) | [`Mordell.regular_1_1_16`](../lean/Extension/JonesPallProof.lean#L80) | [`Split.row_1_1_16`](../lean/Extension/FormsEight.lean#L47) |
| (1, 3, 36) | [`Mordell.regular_1_3_36`](../lean/Extension/JonesPallProof.lean#L83) | [`Split.from113_1_3_36`](../lean/Extension/FormsThree.lean#L104) |
| (1, 4, 36) | [`Mordell.regular_1_4_36`](../lean/Extension/JonesPallProof.lean#L86) | [`Split.row_1_4_36`](../lean/Extension/Form436.lean#L46) |
| (1, 24, 72) | [`Mordell.regular_1_24_72`](../lean/Extension/JonesPallProof.lean#L89) | [`Split.row_1_24_72`](../lean/Extension/SplitRows.lean#L74) |
| (8, 9, 24) | [`Mordell.regular_8_9_24`](../lean/Extension/JonesPallProof.lean#L92) | [`Split.row_8_9_24`](../lean/Extension/SplitRows.lean#L86) |
| (1, 48, 144) | [`Mordell.regular_1_48_144`](../lean/Extension/JonesPallProof.lean#L95) | [`Split.from336_1_48_144`](../lean/Extension/FormsThree.lean#L149) |
| (1, 2, 32) | [`Mordell.regular_1_2_32`](../lean/Extension/JonesPallProof.lean#L98) | [`Split.row_1_2_32`](../lean/Extension/FormsEight.lean#L63) |
| (1, 5, 40) | [`Mordell.regular_1_5_40`](../lean/Extension/JonesPallProof.lean#L101) | [`Split.via_1_5_40`](../lean/Extension/ThreeBases.lean#L68) |
| (1, 5, 25) | [`Mordell.regular_1_5_25`](../lean/Extension/JonesPallProof.lean#L104) | [`Split.row_1_5_25`](../lean/Extension/SplitRows.lean#L99) |
| (1, 8, 64) | [`Mordell.regular_1_8_64`](../lean/Extension/JonesPallProof.lean#L107) | [`Split.row_1_8_64`](../lean/Extension/FormsEight.lean#L95) |

The three starting forms also occur as targets of conditional transfers below. The construction starts from independent regularity proofs for $(1,1,3)$ in [`Mordell.base_three`](../lean/Extension/JonesPallProof.lean#L48), $(1,2,5)$ in [`Mordell.base_ten`](../lean/Extension/JonesPallProof.lean#L51) and $(1,3,10)$ in [`Mordell.base_thirty`](../lean/Extension/JonesPallProof.lean#L54). This distinction matters when following the arrows through the table.

## Twenty forms from three squares

Start with [`three_regular`](../lean/Extension/ThreeRegular.lean#L25). For each other line the third column gives the form used immediately before the matrix transfer. All declarations here have no regularity premise.

| Coefficients | Theorem | Immediate source |
| --- | --- | --- |
| (1, 1, 1) | [`Transfer.reg_1_1_1`](../lean/Extension/RegularTable.lean#L15) | Three squares |
| (1, 1, 2) | [`Transfer.reg_1_1_2`](../lean/Extension/RegularTable.lean#L25) | (1, 1, 4) |
| (1, 1, 4) | [`Transfer.reg_1_1_4`](../lean/Extension/RegularTable.lean#L17) | (1, 1, 1) |
| (1, 1, 5) | [`Transfer.reg_1_1_5`](../lean/Extension/RegularTable.lean#L118) | (1, 5, 5) |
| (1, 1, 8) | [`Transfer.reg_1_1_8`](../lean/Extension/RegularTable.lean#L124) | (1, 1, 1) |
| (1, 2, 2) | [`Transfer.reg_1_2_2`](../lean/Extension/RegularTable.lean#L38) | (1, 1, 1) |
| (1, 2, 3) | [`Transfer.reg_1_2_3`](../lean/Extension/RegularTable.lean#L55) | (1, 3, 6) |
| (1, 2, 4) | [`Transfer.reg_1_2_4`](../lean/Extension/RegularTable.lean#L95) | (1, 2, 8) |
| (1, 2, 6) | [`Transfer.reg_1_2_6`](../lean/Extension/RegularTable.lean#L70) | (2, 3, 6) |
| (1, 2, 8) | [`Transfer.reg_1_2_8`](../lean/Extension/RegularTable.lean#L84) | (1, 1, 1) |
| (1, 2, 16) | [`Transfer.reg_1_2_16`](../lean/Extension/RegularTable.lean#L155) | (1, 1, 1) |
| (1, 3, 6) | [`Transfer.reg_1_3_6`](../lean/Extension/RegularTable.lean#L46) | (1, 1, 2) |
| (1, 4, 4) | [`Transfer.reg_1_4_4`](../lean/Extension/RegularTable.lean#L31) | (1, 1, 4) |
| (1, 4, 8) | [`Transfer.reg_1_4_8`](../lean/Extension/RegularTable.lean#L101) | (1, 2, 4) |
| (1, 5, 5) | [`Transfer.reg_1_5_5`](../lean/Extension/RegularTable.lean#L107) | (1, 1, 1) |
| (1, 8, 8) | [`Transfer.reg_1_8_8`](../lean/Extension/RegularTable.lean#L76) | (1, 1, 1) |
| (1, 8, 16) | [`Transfer.reg_1_8_16`](../lean/Extension/RegularTable.lean#L166) | (1, 2, 16) |
| (1, 8, 24) | [`Transfer.reg_1_8_24`](../lean/Extension/RegularTable.lean#L149) | (3, 8, 24) |
| (2, 3, 6) | [`Transfer.reg_2_3_6`](../lean/Extension/RegularTable.lean#L61) | (1, 2, 2) |
| (3, 8, 24) | [`Transfer.reg_3_8_24`](../lean/Extension/RegularTable.lean#L132) | (1, 1, 1) |

## Sixty-one transfers with their premises supplied

The immediate source and the hypothesis can differ when there are intermediate steps. The final column links to the unconditional proof of the hypothesis. [`Mordell.all_forms`](../lean/Extension/JonesPallProof.lean#L61) gives the resulting theorem for the 95 entries.

| Coefficients | Conditional theorem | Immediate source | Proof of the hypothesis |
| --- | --- | --- | --- |
| (1, 1, 3) | [`Transfer.reg_1_1_3`](../lean/Extension/RegularTable.lean#L220) | (1, 1, 6) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (1, 1, 6) | [`Transfer.reg_1_1_6`](../lean/Extension/RegularTable.lean#L214) | (2, 2, 3) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (1, 1, 9) | [`Transfer.reg_1_1_9`](../lean/Extension/RegularTable.lean#L488) | (1, 4, 36) | [`Mordell.regular_1_4_36`](../lean/Extension/JonesPallProof.lean#L86) |
| (1, 1, 12) | [`Transfer.reg_1_1_12`](../lean/Extension/RegularTable.lean#L387) | (1, 1, 24) | [`Mordell.regular_1_1_24`](../lean/Extension/JonesPallProof.lean#L74) |
| (1, 2, 5) | [`Transfer.reg_1_2_5`](../lean/Extension/RegularTable.lean#L444) | (1, 5, 10) | [`Mordell.regular_5_8_40`](../lean/Extension/JonesPallProof.lean#L77) |
| (1, 2, 10) | [`Transfer.reg_1_2_10`](../lean/Extension/RegularTable.lean#L450) | (2, 5, 10) | [`Mordell.regular_5_8_40`](../lean/Extension/JonesPallProof.lean#L77) |
| (1, 3, 3) | [`Transfer.reg_1_3_3`](../lean/Extension/RegularTable.lean#L226) | (1, 1, 3) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (1, 3, 4) | [`Transfer.reg_1_3_4`](../lean/Extension/RegularTable.lean#L482) | (1, 3, 12) | [`Mordell.regular_1_3_36`](../lean/Extension/JonesPallProof.lean#L83) |
| (1, 3, 9) | [`Transfer.reg_1_3_9`](../lean/Extension/RegularTable.lean#L286) | (1, 1, 3) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (1, 3, 10) | [`Transfer.reg_1_3_10`](../lean/Extension/RegularTable.lean#L351) | (2, 5, 15) | [`Mordell.regular_1_40_120`](../lean/Extension/JonesPallProof.lean#L71) |
| (1, 3, 12) | [`Transfer.reg_1_3_12`](../lean/Extension/RegularTable.lean#L476) | (1, 3, 36) | [`Mordell.regular_1_3_36`](../lean/Extension/JonesPallProof.lean#L83) |
| (1, 3, 18) | [`Transfer.reg_1_3_18`](../lean/Extension/RegularTable.lean#L519) | (2, 6, 9) | [`Mordell.regular_8_9_24`](../lean/Extension/JonesPallProof.lean#L92) |
| (1, 3, 30) | [`Transfer.reg_1_3_30`](../lean/Extension/RegularTable.lean#L357) | (1, 3, 10) | [`Mordell.regular_1_40_120`](../lean/Extension/JonesPallProof.lean#L71) |
| (1, 4, 6) | [`Transfer.reg_1_4_6`](../lean/Extension/RegularTable.lean#L190) | (2, 3, 8) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (1, 4, 12) | [`Transfer.reg_1_4_12`](../lean/Extension/RegularTable.lean#L405) | (1, 1, 12) | [`Mordell.regular_1_1_24`](../lean/Extension/JonesPallProof.lean#L74) |
| (1, 4, 16) | [`Transfer.reg_1_4_16`](../lean/Extension/RegularTable.lean#L462) | (1, 1, 16) | [`Mordell.regular_1_1_16`](../lean/Extension/JonesPallProof.lean#L80) |
| (1, 4, 24) | [`Transfer.reg_1_4_24`](../lean/Extension/RegularTable.lean#L196) | (1, 4, 6) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (1, 5, 8) | [`Transfer.reg_1_5_8`](../lean/Extension/RegularTable.lean#L543) | (1, 5, 40) | [`Mordell.regular_1_5_40`](../lean/Extension/JonesPallProof.lean#L101) |
| (1, 5, 10) | [`Transfer.reg_1_5_10`](../lean/Extension/RegularTable.lean#L438) | (2, 5, 10) | [`Mordell.regular_5_8_40`](../lean/Extension/JonesPallProof.lean#L77) |
| (1, 6, 6) | [`Transfer.reg_1_6_6`](../lean/Extension/RegularTable.lean#L232) | (2, 2, 3) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (1, 6, 9) | [`Transfer.reg_1_6_9`](../lean/Extension/RegularTable.lean#L293) | (1, 1, 6) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (1, 6, 18) | [`Transfer.reg_1_6_18`](../lean/Extension/RegularTable.lean#L501) | (1, 24, 72) | [`Mordell.regular_1_24_72`](../lean/Extension/JonesPallProof.lean#L89) |
| (1, 6, 24) | [`Transfer.reg_1_6_24`](../lean/Extension/RegularTable.lean#L250) | (2, 3, 8) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (1, 8, 32) | [`Transfer.reg_1_8_32`](../lean/Extension/RegularTable.lean#L537) | (1, 2, 32) | [`Mordell.regular_1_2_32`](../lean/Extension/JonesPallProof.lean#L98) |
| (1, 8, 40) | [`Transfer.reg_1_8_40`](../lean/Extension/RegularTable.lean#L456) | (5, 8, 40) | [`Mordell.regular_5_8_40`](../lean/Extension/JonesPallProof.lean#L77) |
| (1, 9, 9) | [`Transfer.reg_1_9_9`](../lean/Extension/RegularTable.lean#L494) | (1, 1, 9) | [`Mordell.regular_1_4_36`](../lean/Extension/JonesPallProof.lean#L86) |
| (1, 9, 12) | [`Transfer.reg_1_9_12`](../lean/Extension/RegularTable.lean#L418) | (1, 1, 12) | [`Mordell.regular_1_1_24`](../lean/Extension/JonesPallProof.lean#L74) |
| (1, 9, 24) | [`Transfer.reg_1_9_24`](../lean/Extension/RegularTable.lean#L425) | (1, 1, 24) | [`Mordell.regular_1_1_24`](../lean/Extension/JonesPallProof.lean#L74) |
| (1, 10, 30) | [`Transfer.reg_1_10_30`](../lean/Extension/RegularTable.lean#L321) | (1, 40, 120) | [`Mordell.regular_1_40_120`](../lean/Extension/JonesPallProof.lean#L71) |
| (1, 12, 12) | [`Transfer.reg_1_12_12`](../lean/Extension/RegularTable.lean#L238) | (1, 6, 6) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (1, 16, 16) | [`Transfer.reg_1_16_16`](../lean/Extension/RegularTable.lean#L469) | (1, 1, 16) | [`Mordell.regular_1_1_16`](../lean/Extension/JonesPallProof.lean#L80) |
| (1, 16, 24) | [`Transfer.reg_1_16_24`](../lean/Extension/RegularTable.lean#L172) | (1, 6, 16) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (1, 16, 48) | [`Transfer.reg_1_16_48`](../lean/Extension/RegularTable.lean#L531) | (3, 16, 48) | [`Mordell.regular_1_48_144`](../lean/Extension/JonesPallProof.lean#L95) |
| (1, 24, 24) | [`Transfer.reg_1_24_24`](../lean/Extension/RegularTable.lean#L256) | (1, 6, 24) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (2, 2, 3) | [`Transfer.reg_2_2_3`](../lean/Extension/RegularTable.lean#L202) | (1, 4, 6) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (2, 3, 3) | [`Transfer.reg_2_3_3`](../lean/Extension/RegularTable.lean#L244) | (1, 6, 6) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (2, 3, 8) | [`Transfer.reg_2_3_8`](../lean/Extension/RegularTable.lean#L178) | (1, 6, 16) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (2, 3, 9) | [`Transfer.reg_2_3_9`](../lean/Extension/RegularTable.lean#L507) | (1, 6, 18) | [`Mordell.regular_1_24_72`](../lean/Extension/JonesPallProof.lean#L89) |
| (2, 3, 12) | [`Transfer.reg_2_3_12`](../lean/Extension/RegularTable.lean#L262) | (1, 6, 24) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (2, 3, 18) | [`Transfer.reg_2_3_18`](../lean/Extension/RegularTable.lean#L300) | (2, 2, 3) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (2, 3, 48) | [`Transfer.reg_2_3_48`](../lean/Extension/RegularTable.lean#L274) | (1, 6, 16) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (2, 5, 6) | [`Transfer.reg_2_5_6`](../lean/Extension/RegularTable.lean#L363) | (1, 10, 30) | [`Mordell.regular_1_40_120`](../lean/Extension/JonesPallProof.lean#L71) |
| (2, 5, 10) | [`Transfer.reg_2_5_10`](../lean/Extension/RegularTable.lean#L432) | (5, 8, 40) | [`Mordell.regular_5_8_40`](../lean/Extension/JonesPallProof.lean#L77) |
| (2, 5, 15) | [`Transfer.reg_2_5_15`](../lean/Extension/RegularTable.lean#L327) | (1, 10, 30) | [`Mordell.regular_1_40_120`](../lean/Extension/JonesPallProof.lean#L71) |
| (2, 6, 9) | [`Transfer.reg_2_6_9`](../lean/Extension/RegularTable.lean#L513) | (8, 9, 24) | [`Mordell.regular_8_9_24`](../lean/Extension/JonesPallProof.lean#L92) |
| (2, 6, 15) | [`Transfer.reg_2_6_15`](../lean/Extension/RegularTable.lean#L369) | (2, 5, 6) | [`Mordell.regular_1_40_120`](../lean/Extension/JonesPallProof.lean#L71) |
| (3, 3, 4) | [`Transfer.reg_3_3_4`](../lean/Extension/RegularTable.lean#L393) | (1, 1, 12) | [`Mordell.regular_1_1_24`](../lean/Extension/JonesPallProof.lean#L74) |
| (3, 3, 8) | [`Transfer.reg_3_3_8`](../lean/Extension/RegularTable.lean#L399) | (1, 1, 24) | [`Mordell.regular_1_1_24`](../lean/Extension/JonesPallProof.lean#L74) |
| (3, 4, 4) | [`Transfer.reg_3_4_4`](../lean/Extension/RegularTable.lean#L208) | (2, 2, 3) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (3, 4, 12) | [`Transfer.reg_3_4_12`](../lean/Extension/RegularTable.lean#L412) | (1, 4, 12) | [`Mordell.regular_1_1_24`](../lean/Extension/JonesPallProof.lean#L74) |
| (3, 4, 36) | [`Transfer.reg_3_4_36`](../lean/Extension/RegularTable.lean#L307) | (3, 4, 4) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (3, 8, 8) | [`Transfer.reg_3_8_8`](../lean/Extension/RegularTable.lean#L184) | (2, 3, 8) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (3, 8, 12) | [`Transfer.reg_3_8_12`](../lean/Extension/RegularTable.lean#L268) | (2, 3, 12) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (3, 8, 48) | [`Transfer.reg_3_8_48`](../lean/Extension/RegularTable.lean#L280) | (2, 3, 48) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (3, 8, 72) | [`Transfer.reg_3_8_72`](../lean/Extension/RegularTable.lean#L314) | (3, 8, 8) | [`Mordell.regular_1_6_16`](../lean/Extension/JonesPallProof.lean#L68) |
| (3, 10, 30) | [`Transfer.reg_3_10_30`](../lean/Extension/RegularTable.lean#L333) | (1, 10, 30) | [`Mordell.regular_1_40_120`](../lean/Extension/JonesPallProof.lean#L71) |
| (3, 16, 48) | [`Transfer.reg_3_16_48`](../lean/Extension/RegularTable.lean#L525) | (1, 48, 144) | [`Mordell.regular_1_48_144`](../lean/Extension/JonesPallProof.lean#L95) |
| (3, 40, 120) | [`Transfer.reg_3_40_120`](../lean/Extension/RegularTable.lean#L345) | (1, 40, 120) | [`Mordell.regular_1_40_120`](../lean/Extension/JonesPallProof.lean#L71) |
| (5, 6, 15) | [`Transfer.reg_5_6_15`](../lean/Extension/RegularTable.lean#L339) | (3, 10, 30) | [`Mordell.regular_1_40_120`](../lean/Extension/JonesPallProof.lean#L71) |
| (5, 8, 24) | [`Transfer.reg_5_8_24`](../lean/Extension/RegularTable.lean#L375) | (1, 40, 120) | [`Mordell.regular_1_40_120`](../lean/Extension/JonesPallProof.lean#L71) |
| (8, 15, 24) | [`Transfer.reg_8_15_24`](../lean/Extension/RegularTable.lean#L381) | (5, 8, 24) | [`Mordell.regular_1_40_120`](../lean/Extension/JonesPallProof.lean#L71) |

## The seven additional entries

[`Seven.tableI_regular`](../lean/Extension/JonesPallTable.lean#L61) adds these entries. The proof of $(1,1,21)$ uses the determinant 21 calculation. The remaining six use matrix transfers.

| Coefficients | Unconditional theorem |
| --- | --- |
| (1, 1, 21) | [`Seven.regular_1_1_21`](../lean/Extension/SevenRegular.lean#L88) |
| (1, 9, 21) | [`Seven.regular_1_9_21`](../lean/Extension/JonesPallTable.lean#L34) |
| (1, 12, 36) | [`Seven.regular_1_12_36`](../lean/Extension/JonesPallTable.lean#L46) |
| (1, 21, 21) | [`Seven.regular_1_21_21`](../lean/Extension/JonesPallTable.lean#L28) |
| (3, 3, 7) | [`Seven.regular_3_3_7`](../lean/Extension/JonesPallTable.lean#L16) |
| (3, 7, 7) | [`Seven.regular_3_7_7`](../lean/Extension/JonesPallTable.lean#L22) |
| (3, 7, 63) | [`Seven.regular_3_7_63`](../lean/Extension/JonesPallTable.lean#L40) |

## Independent finite calculations

Run `python -B scripts/check_regularity.py` at the repository root. The [script](../scripts/check_regularity.py) reads the literal data in the Lean sources. It traces the 80 transfers in the original table to their starting forms and checks all 132 return matrices there. It also checks eight transfers in `ThreeBases`, six extra transfers, 31 branches of 16 residue tests and one descent on even integers.

For each matrix, evaluating the two quadratic forms on the three coordinate vectors and their three pairwise sums determines every coefficient. For the divisibility checks the script uses the full cube modulo the least common multiple of the denominator and the congruence modulus. This permits comparison with Lean's shorter periods. The four restricted tests omit precisely the classes treated by binary descent or rotations. The calculation also checks seven local embeddings.

The 126 transfer steps use 219 return matrices. Of 73,166 residue vectors, 29,865 belong to the return classes and all have a valid integral image. The script checks the finite matrix data. The [Lean verification](lean-bridge.md) also checks the arguments about arbitrary integers, including the four exceptional classes.
