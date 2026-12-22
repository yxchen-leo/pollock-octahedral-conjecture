import Solution
import Mathlib.RingTheory.PowerSeries.Basic

set_option autoImplicit false

namespace Octahedral.Series

open PowerSeries
open scoped Classical

theorem strictly_increasing : StrictMono octahedral :=
  strictMono_nat_of_lt_succ (fun i => by rw [oct_step]; omega)

/-- The formal series with a coefficient 1 at each octahedral exponent,
including 0. Strict monotonicity ensures there are no repeated exponents. -/
noncomputable def series : PowerSeries ℕ :=
  PowerSeries.mk fun n => if ∃ i, n = octahedral i then 1 else 0

theorem single (n : ℕ) :
    0 < coeff n series ↔ ∃ i, n = octahedral i := by
  simp only [series, coeff_mk]
  split <;> simp_all

theorem product_pos (n : ℕ) (f g : PowerSeries ℕ) :
    0 < coeff n (f*g) ↔ ∃ a b : ℕ, a+b=n ∧ 0 < coeff a f ∧ 0 < coeff b g := by
  rw [coeff_mul]
  constructor
  · intro h
    by_contra! h'
    apply (Nat.ne_of_gt h)
    refine Finset.sum_eq_zero fun ⟨a,b⟩ hab => ?_
    have e : a+b=n := Finset.mem_antidiagonal.mp hab
    by_cases ha : 0 < coeff a f
    · have h0 : coeff b g = 0 := Nat.eq_zero_of_le_zero (h' a b e ha)
      exact mul_eq_zero_of_right _ h0
    · exact mul_eq_zero_of_left (by simpa using ha : coeff a f = 0) _
  · rintro ⟨a,b,he,ha,hb⟩
    have mem : (a,b) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr he
    exact lt_of_lt_of_le (Nat.mul_pos ha hb)
      (Finset.single_le_sum (f := fun p : ℕ × ℕ => coeff p.1 f * coeff p.2 g)
        (fun _ _ => Nat.zero_le _) mem)

/-- Positivity of a coefficient of *any* power is exactly the finite
representation problem. There is no assumption on regularity or coverage. -/
theorem support (k n : ℕ) :
    0 < coeff n (series^k) ↔ ∃ t : Fin k → ℕ, n = ∑ j, octahedral (t j) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    constructor
    · intro h
      refine ⟨fun _ => 0,?_⟩
      split at h <;> simp_all
    · rintro ⟨t,rfl⟩
      simp
  | succ k ih =>
    rw [pow_succ', product_pos]
    constructor
    · rintro ⟨a,b,he,ha,hb⟩
      obtain ⟨x,rfl⟩ := (single a).mp ha
      obtain ⟨t,rfl⟩ := (ih b).mp hb
      exact ⟨Fin.cons x t, by rw [Fin.sum_univ_succ]; simpa using he.symm⟩
    · rintro ⟨t,rfl⟩
      refine ⟨octahedral (t 0), ∑ j : Fin k, octahedral (t j.succ),
        (Fin.sum_univ_succ (fun j => octahedral (t j))).symm, (single _).mpr ⟨_,rfl⟩, (ih _).mpr ?_⟩
      exact ⟨fun j => t j.succ,rfl⟩

theorem oeis_iff :
    (∀ n : ℕ, 0 < coeff n (series^7)) ↔
      ∀ n : ℕ, ∃ x : Fin 7 → ℕ, ∑ i, x i * (2*x i^2+1) / 3 = n := by
  simp only [support,octahedral,eq_comm]

theorem finite_coefficients (n : ℕ) (h : n ≤ 1475643280855662681412611) :
    0 < coeff n (series^7) := (support 7 n).mpr (finite_checked n h).1

theorem sixth_gap : coeff 17 (series^6) = 0 :=
  Nat.eq_zero_of_not_pos fun h => six_fail ((support 6 17).mp h)

end Octahedral.Series
