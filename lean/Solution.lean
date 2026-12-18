import Pollock
import OctahedralSharp
import RegularTransfer
import FiveTransfer

set_option autoImplicit false

namespace Octahedral

/-- The seven-positive statement with both computational inputs explicit. -/
theorem pollock_positive (five : ShiftedFive) (reg : JonesPall) (cov : H3) :
    ∀ n : ℕ, 251 ≤ n → Positive 7 n :=
  all_positive (shift_five_iff.mp five) (regular_input reg) cov

/-- The zero-allowed target in the order used for A282349. -/
theorem pollock (five : ShiftedFive) (reg : JonesPall) (cov : H3) :
    ∀ n : ℕ, ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) :=
  all_nonnegative (shift_five_iff.mp five) (regular_input reg) cov

/-- The formal A131280 target uses the opposite order of equality. -/
theorem a131280 (five : ShiftedFive) (reg : JonesPall) (cov : H3) :
    ∀ n : ℕ, ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n := by
  intro n
  obtain ⟨k,hk⟩ := pollock five reg cov n
  exact ⟨k,hk.symm⟩

theorem positive_exceptions (five : ShiftedFive) (reg : JonesPall) (cov : H3) :
    exceptions.card = 85 ∧ ∀ n : ℕ, 0 < n → (n ∈ exceptions ↔ ¬Positive 7 n) := by
  refine ⟨exception_count, ?_⟩
  intro n hn
  rw [exception_iff]
  refine ⟨fun h => h.2.2, fun h => ⟨hn,?_,h⟩⟩
  by_contra! h'
  exact h (pollock_positive five reg cov n h')

/-- The following statements have no external inputs. -/
theorem finite_checked :
    ∀ n : ℕ, n ≤ 101926714406744 →
      (∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i)) ∧ (251 ≤ n → Positive 7 n) :=
  fun n hn => ⟨checked_pollock n hn, fun h => checked_positive n h hn⟩

theorem obstructions :
    (¬ ∃ k : Fin 6 → ℕ, 17 = ∑ i, octahedral (k i)) ∧ ¬Positive 7 250 :=
  ⟨six_fail, sharp⟩

theorem exact_small_exceptions :
    exceptions.card = 85 ∧ ∀ n : ℕ, (n ∈ exceptions ↔ 1 ≤ n ∧ n ≤ 250 ∧ ¬Positive 7 n) :=
  ⟨exception_count, exception_iff⟩

end Octahedral
