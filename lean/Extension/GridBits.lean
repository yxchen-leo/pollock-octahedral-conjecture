import GridEngine

/-! Extraction, composition, and intersections of bits in the verifier. -/
set_option autoImplicit false
namespace Octahedral.Grid

theorem span_eq (n : Nat) : spanBits n = 2^n-1 := by
  change (1 <<< n) - 1 = _
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem pick_eq (x i w : Nat) : pick x i (spanBits w) = x / 2^i % 2^w := by
  change (x >>> i) &&& spanBits w = _
  rw [span_eq,Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod]

theorem bit_one (x n : Nat) : pick x n 1 = 1 ↔ x.testBit n = true := by
  change (x >>> n) &&& 1 = 1 ↔ _
  rw [Nat.shiftRight_eq_div_pow,Nat.and_one_is_mod,Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]

theorem bit_window (x i w n : Nat) (h : n < w) :
    (pick x i (spanBits w)).testBit n = x.testBit (i+n) := by
  rw [pick_eq,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and,
    ← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]

theorem hit_or {a b n : Nat} (h : Nat.testBit (Nat.lor a b) n) :
    a.testBit n = true ∨ b.testBit n = true := by
  change (a ||| b).testBit n = true at h
  rwa [Nat.testBit_or,Bool.or_eq_true] at h

theorem hit_and {a b n : Nat} (h : Nat.testBit (Nat.land a b) n) :
    a.testBit n = true ∧ b.testBit n = true := by
  change (a &&& b).testBit n = true at h
  rwa [Nat.testBit_and,Bool.and_eq_true] at h

theorem hit_cond {a b n : Nat} {v : Bool} (h : Nat.testBit (bif v then a else b) n) :
    (v = true ∧ a.testBit n = true) ∨ (v = false ∧ b.testBit n = true) := by
  cases v <;> simp_all

theorem hit_guard {a n : Nat} {v : Bool} (h : Nat.testBit (bif v then a else 0) n) :
    v = true ∧ a.testBit n = true := by
  cases v <;> simp_all

theorem eq_test {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

theorem page_eq (x w i : Nat) : page x w i = obtainPage x w i := by
  cases i <;> rfl

end Octahedral.Grid
