import PolynomialStatement
import Complete

/-!
Read the theorem in the language of PolynomialStatement.lean.
The equivalences hold for every tuple length, including zero.
-/
set_option autoImplicit false
namespace PollockPolynomial
open Octahedral

theorem represents_iff {k n : ℕ} (x : Fin k → ℕ) :
    Represents n x ↔ n = ∑ i, octahedral (x i) := by
  unfold Represents
  rw [List.sum_ofFn]
  simp_rw [← oct_scale, ← Finset.mul_sum]
  exact Nat.mul_right_inj (by decide : 3 ≠ 0)

theorem count_iff (k n : ℕ) :
    (∃ x : Fin k → ℕ, Represents n x) ↔ ∃ x : Fin k → ℕ, n = ∑ i, octahedral (x i) :=
  exists_congr fun x => represents_iff x

theorem exactly_iff (k n : ℕ) : Exactly k n ↔ Positive k n :=
  exists_congr fun x => and_congr_right fun _ => represents_iff x

theorem atMost_iff (k n : ℕ) : AtMost k n ↔ ∃ j ≤ k, Positive j n :=
  exists_congr fun j => and_congr_right fun _ => exactly_iff j n

theorem checked : Statement := by
  refine ⟨fun n => (count_iff 7 n).mpr (Complete.pollock n),
    fun n => (atMost_iff 7 n).mpr (Complete.at_most_seven n),
    fun n h => (exactly_iff 7 n).mpr (Complete.pollock_positive n h),
    fun k => (forall_congr' (count_iff k)).trans (Complete.optimal_count k),
    fun k => (forall_congr' (atMost_iff k)).trans (Complete.optimal_at_most k),
    fun N => ?_, fun k => (atMost_iff k 17).trans (Paper.at_most_seventeen k),
    fun h => sharp ((exactly_iff 7 250).mp h), by decide +kernel, rfl, ?_⟩
  · simp only [exactly_iff]
    exact Complete.optimal_threshold N
  · intro n
    have h : omissions.toFinset = exceptions := Paper.listed_exceptions.2.2
    rw [← List.mem_toFinset, h, exactly_iff]
    constructor
    · intro mem
      have pos := ((exception_iff n).mp mem).1
      exact ⟨pos, (Complete.positive_exceptions.2 n pos).mp mem⟩
    · rintro ⟨pos, no⟩
      exact (Complete.positive_exceptions.2 n pos).mpr no

end PollockPolynomial

#print axioms PollockPolynomial.represents_iff
#print axioms PollockPolynomial.count_iff
#print axioms PollockPolynomial.exactly_iff
#print axioms PollockPolynomial.atMost_iff
#print axioms PollockPolynomial.checked
