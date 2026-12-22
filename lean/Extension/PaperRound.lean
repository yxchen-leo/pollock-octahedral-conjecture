import PaperScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The integer cut is exactly the asymmetric ceiling and floor of the
manuscript, including at equality. No approximate real arithmetic is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Paper

noncomputable def realY (n S : ℕ) : ℝ :=
  (3*(n:ℝ)/(2*(S:ℝ)^3)) ^ (((3:ℕ):ℝ)⁻¹)

theorem cube_Y (n S : ℕ) : 0 ≤ realY n S ∧ (realY n S)^3 = 3*(n:ℝ)/(2*(S:ℝ)^3) :=
  ⟨Real.rpow_nonneg (by positivity) _,Real.rpow_inv_natCast_pow (by positivity) (by decide)⟩

theorem Y_bounds {n S : ℕ} (lo : 4*S^3 ≤ n) (hi : n < 32*S^3) :
    29/16 < realY n S ∧ realY n S < 117/32 := by
  have hS : 0<S := by by_contra! h; have := Nat.eq_zero_of_le_zero h; subst S; omega
  obtain ⟨hp,hY⟩ := cube_Y n S
  have small : (6:ℝ) ≤ (realY n S)^3 := by
    rw [hY,le_div_iff₀ (by positivity)]
    linarith only [show 4*(S:ℝ)^3 ≤ n by exact_mod_cast lo]
  have big : (realY n S)^3 < (48:ℝ) := by
    rw [hY,div_lt_iff₀ (by positivity)]
    linarith only [show (n:ℝ) < 32*(S:ℝ)^3 by exact_mod_cast hi]
  exact ⟨lt_of_pow_lt_pow_left₀ 3 hp (lt_of_lt_of_le (by norm_num) small),
    lt_of_pow_lt_pow_left₀ 3 (by norm_num) (lt_trans big (by norm_num))⟩

theorem cut_bounds {n S a : ℕ} (hS : 0 < S)
    (lo : 2*a^3 < 3*n) (hi : 3*n ≤ 2*(a+1)^3) :
    a < realY n S*S ∧ realY n S*S ≤ (a:ℝ)+1 := by
  obtain ⟨hp,hY⟩ := cube_Y n S
  have e : 2*(realY n S*S)^3 = 3*(n:ℝ) := by
    rw [mul_pow,hY]
    field_simp
  have h : 0 ≤ realY n S*S := by positivity
  constructor
  · apply lt_of_pow_lt_pow_left₀ 3 h
    linarith only [e,show 2*(a:ℝ)^3 < 3*n by exact_mod_cast lo]
  · apply (pow_le_pow_iff_left₀ h (by positivity) (by decide : 3 ≠ 0)).mp
    linarith only [e,show 3*(n:ℝ) ≤ 2*((a:ℝ)+1)^3 by exact_mod_cast hi]

theorem round_eq {n R s a x y z : ℕ} (hR : 0<R) (hs : 0<s)
    (lo : 2*a^3 < 3*n) (hi : 3*n ≤ 2*(a+1)^3)
    (yl : y*s ≤ a) (yh : a+1 ≤ (y+1)*s)
    (zl : a+1+z*s ≤ x) (zh : x ≤ a+(z+1)*s) :
    let Y := realY n (R*s)
    let Z := (x:ℝ)/((R:ℝ)*s)-Y
    ⌈Y*((R:ℝ)*s)⌉₊ = a+1 ∧ ⌈(R:ℝ)*Y⌉₊ = y+1 ∧ ⌊(R:ℝ)*Z⌋₊ = z ∧
      y=a/s ∧ z=(x-a-1)/s := by
  intro Y Z
  have c : a < Y*((R:ℝ)*s) ∧ Y*((R:ℝ)*s) ≤ (a:ℝ)+1 := by
    simpa only [Nat.cast_mul] using cut_bounds (Nat.mul_pos hR hs) lo hi
  have ps : 0<(s:ℝ) := by positivity
  have e : (R:ℝ)*Z*s = x-Y*((R:ℝ)*s) := by unfold Z; field_simp
  have low : z ≤ (R:ℝ)*Z := by
    apply (mul_le_mul_iff_left₀ ps).mp
    rw [e]
    linarith only [c.2,show (a:ℝ)+1+z*(s:ℝ) ≤ x by exact_mod_cast zl]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Nat.ceil_eq_iff (by omega),Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    exact c
  · rw [Nat.ceil_eq_iff (by omega),Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    constructor
    · apply (mul_lt_mul_iff_left₀ ps).mp
      linarith only [c.1,show (y:ℝ)*s ≤ a by exact_mod_cast yl]
    · apply (mul_le_mul_iff_left₀ ps).mp
      linarith only [c.2,show (a:ℝ)+1 ≤ ((y:ℝ)+1)*s by exact_mod_cast yh]
  · apply (Nat.floor_eq_iff ((Nat.cast_nonneg z).trans low)).mpr
    refine ⟨low,(mul_lt_mul_iff_left₀ ps).mp ?_⟩
    rw [e]
    linarith only [c.1,show (x:ℝ) ≤ a+((z:ℝ)+1)*s by exact_mod_cast zh]
  · have u := (Nat.le_div_iff_mul_le hs).mpr yl
    have v := (Nat.div_lt_iff_lt_mul hs).mpr (show a < (y+1)*s from yh)
    omega
  · have u := (Nat.le_div_iff_mul_le hs).mpr (show z*s ≤ x-a-1 by omega)
    have v := (Nat.div_lt_iff_lt_mul hs).mpr (show x-a-1 < (z+1)*s by omega)
    omega

end Octahedral.Paper
