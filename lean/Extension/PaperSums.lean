import DirectRational

/-! Zero padding in both directions, and the ternary criterion in Section 1. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Octahedral.Paper

theorem remove_zero_indices {k : ℕ} (x : Fin k → ℕ) :
    ∃ j ≤ k, Positive j (∑ i, octahedral (x i)) := by
  induction k with
  | zero => exact ⟨0, le_rfl, x, fun i => Fin.elim0 i, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj, r⟩ := ih (fun i => x i.succ)
    rw [Fin.sum_univ_succ]
    by_cases h : x 0 = 0
    · exact ⟨j, Nat.le.step hj, by simpa only [h, show octahedral 0 = 0 by rfl, zero_add] using r⟩
    · exact ⟨j+1, Nat.succ_le_succ hj, pos_cons r _ (Nat.pos_of_ne_zero h)⟩

/-- The empty sum is permitted when the target is zero. -/
theorem at_most_iff (k n : ℕ) :
    (∃ x : Fin k → ℕ, n = ∑ i, octahedral (x i)) ↔ ∃ j ≤ k, Positive j n :=
  ⟨fun ⟨x, hx⟩ => hx.symm ▸ remove_zero_indices x,
   fun ⟨_, hj, x, _, hx⟩ => Reduced.pad hj ⟨x, hx⟩⟩

private theorem rational_sq (z : ℤ) :
    (z.natAbs : ℚ)^2 = (z : ℚ)^2 := by
  simpa only [Int.cast_pow,Int.cast_natCast] using
    congrArg (fun u : ℤ => (u : ℚ)) (Int.natAbs_sq z)

/-- The quotient in equation (1.3), before imposing any integral condition. -/
def ternaryTarget (n u t : ℕ) (f : Fin 3 → ℕ) : ℚ :=
  ((n : ℚ) - octahedral u - 2 * ∑ i, (octahedral (f i * t) : ℚ)) / (4*t)

theorem integer_vector {n u t a : ℕ} {f : Fin 3 → ℕ} (X : Fin 3 → ℤ)
    (hu : 0 < u) (ht : 0 < t) (ha : IsLeast (Set.range f) a)
    (rep : ternaryTarget n u t f = ∑ i, (f i : ℚ) * (X i : ℚ)^2)
    (bound : ternaryTarget n u t f < (a : ℚ)^3*t^2) :
    Positive 7 n := by
  let m := f 0 * (X 0).natAbs^2 + f 1 * (X 1).natAbs^2 + f 2 * (X 2).natAbs^2
  have h : ternaryTarget n u t f = (m : ℚ) := by
    simpa only [Fin.sum_univ_three, m, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      rational_sq] using rep
  rw [h] at bound
  have hm : m < a^3*t^2 := by exact_mod_cast bound
  rw [ternaryTarget, Fin.sum_univ_three, div_eq_iff (by positivity : (4:ℚ)*t ≠ 0),
    sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h
  norm_cast at h
  have hl (i : Fin 3) : a ≤ f i := ha.2 (Set.mem_range_self i)
  refine from_form (m:=m) (x:=(X 0).natAbs) (y:=(X 1).natAbs) (z:=(X 2).natAbs)
    (t:=t) hu (hl 0) (hl 1) (hl 2) rfl ?_ ?_
  all_goals linarith only [h, Nat.mul_lt_mul_of_pos_left hm (by positivity : 0 < 4*t)]

theorem positive_value (x : ℕ) : 0 < octahedral x ↔ 0 < x := by
  cases x
  · rfl
  · simp [oct_step, ← Nat.add_assoc]

theorem at_most_seventeen (k : ℕ) : (∃ j ≤ k, Positive j 17) ↔ 7 ≤ k :=
  (at_most_iff k 17).symm.trans (Reduced.seventeen k)

/-- Equation (5.4) over integers, before the divisibility argument. -/
theorem scaled_numerator (n s x e J u f g i w : ℤ)
    (he : signedP x = n + 8 * (33554432*s) * e) (hx : x = u + J*s) :
    3*(n - signedP u - 2*(signedP (f*(w*s)) + signedP (g*(w*s)) + signedP (i*(w*s)))) =
      s*(J*(6*x^2+1) + 2*J^3*s^2 - 24*33554432*e - 6*x*J^2*s -
        4*(f^3+g^3+i^3)*w^3*s^2 - 2*(f+g+i)*w) := by
  subst x
  linarith only [he, scale_signed (u+J*s), scale_signed u,
    scale_signed (f*(w*s)), scale_signed (g*(w*s)), scale_signed (i*(w*s))]

/-- The decimal list in verification/exceptions.json. -/
def exceptionList : List ℕ :=
  [1,2,3,4,5,6,8,9,10,11,13,14,15,16,18,
   19,20,21,23,24,26,28,29,31,33,34,36,38,39,41,
   44,46,47,49,51,52,54,56,57,59,62,64,67,69,72,
   74,77,82,85,87,90,92,95,99,100,105,110,112,117,123,
   125,128,130,135,138,143,148,153,161,166,171,174,176,178,191,
   196,201,204,209,212,214,217,219,244,250]

theorem listed_exceptions :
    exceptionList.Pairwise (· < ·) ∧ exceptionList.length = 85 ∧
      exceptionList.toFinset = exceptions := by
  decide +kernel

end Octahedral.Paper
