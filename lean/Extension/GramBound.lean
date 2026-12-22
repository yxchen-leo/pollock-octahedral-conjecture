import GramReduce

/-!
A sufficient determinant bound for the finite classification.
When h is negative the last reduction inequality offsets the
negative cross term in the determinant.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Mordell

theorem determinant_bound {P : Gram} (hr : Reduced P) :
    P.a*P.b*P.c ≤ 4*det P := by
  obtain ⟨ha,hab,hbc,hf,hg,hfb,hga,hha,hah,hs⟩ := hr
  have hb : 0 < P.b := by omega
  have hc : 0 < P.c := by omega
  have h₁ : 4*P.a*P.f^2 ≤ P.a*P.b*(2*P.f) := by
    have v := mul_le_mul_of_nonneg_left hfb (show 0 ≤ 2*P.a*P.f by positivity)
    linarith
  have h₂ : 4*P.b*P.g^2 ≤ P.a*P.b*(2*P.g) := by
    have v := mul_le_mul_of_nonneg_left hga (show 0 ≤ 2*P.b*P.g by positivity)
    linarith
  have h₃ : 4*P.c*P.h^2 ≤ P.a*P.b*P.c := by
    have v : 4*P.h^2 ≤ P.a*P.b := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hha) (sub_nonneg.mpr hah)]
    linarith [mul_le_mul_of_nonneg_left v hc.le]
  have hn : 0 ≤ P.a*P.b := by positivity
  unfold det
  by_cases hh : 0 ≤ P.h
  · have t : 2*P.f + 2*P.g ≤ 2*P.c := by omega
    have v := mul_le_mul_of_nonneg_left t hn
    linarith [show 0 ≤ P.f*P.g*P.h by positivity]
  · have t : 2*(P.f+P.g-P.h) ≤ 2*P.c := by omega
    have v := mul_le_mul_of_nonneg_left t hn
    have u : 2*P.f*(2*P.g) ≤ P.b*P.a :=
      mul_le_mul hfb hga (by omega) hb.le
    linarith [mul_le_mul_of_nonpos_right u (show P.h ≤ 0 by omega)]

theorem small_bounds {P : Gram} (hr : Reduced P) (hD : det P ≤ 30) :
    P.a ≤ 4 ∧ P.b ≤ 10 ∧ P.c ≤ 120 ∧ P.a*P.b*P.b ≤ 120 := by
  have ha := hr.pos
  have hb := hr.ab
  have hc := hr.bc
  have h := determinant_bound hr
  have hab : P.a*P.b ≥ 1 := by
    have : 0 < P.b := by omega
    exact (show 0 < P.a*P.b by positivity)
  have hbb : P.a*P.b*P.b ≤ 120 :=
    (mul_le_mul_of_nonneg_left hc (by omega : 0 ≤ P.a*P.b)).trans (by omega)
  refine ⟨?_,?_,?_,hbb⟩
  · by_contra! h5
    have h25 : 5*5 ≤ P.a*P.b := mul_le_mul (by omega) (by omega) (by decide) (by omega)
    have h125 : (5:ℤ)*5*5 ≤ P.a*P.b*P.b :=
      mul_le_mul h25 (by omega) (by decide) (by omega)
    omega
  · have h1 : P.b*P.b ≤ P.a*P.b*P.b := by
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ P.a by omega) (sq_nonneg P.b)]
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_right hab (show 0 ≤ P.c by omega)
    linarith

end Octahedral.Mordell
