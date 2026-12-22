import CoverPeriod
import CubicFilter
import LocalProfiles
import OctahedralSeries
import SmallTable

set_option autoImplicit false

namespace Octahedral.Reduced

open PowerSeries

/-- The replacement obligations imply the original hypotheses and follow
from them. The finite module names and statement types are unchanged. -/
theorem inputs_iff :
    (JonesPall ∧ H3) ↔ (Transfer.Remaining ∧ Cover.Remaining) :=
  and_congr Transfer.jonesPall_iff Cover.h3_iff

theorem positive (reg : Transfer.Remaining) (cov : Cover.Remaining) :
    ∀ n : ℕ, 251 ≤ n → Positive 7 n :=
  pollock_positive (Transfer.jonesPall_iff.mpr reg) (Cover.h3_iff.mpr cov)

theorem seven (reg : Transfer.Remaining) (cov : Cover.Remaining) :
    ∀ n : ℕ, ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) :=
  pollock (Transfer.jonesPall_iff.mpr reg) (Cover.h3_iff.mpr cov)

theorem a282349 (reg : Transfer.Remaining) (cov : Cover.Remaining) :
    ∀ n : ℕ, 0 < coeff n (Series.series^7) :=
  fun n => (Series.support 7 n).mpr (seven reg cov n)

theorem a131280 (reg : Transfer.Remaining) (cov : Cover.Remaining) :
    ∀ n : ℕ, ∃ x : Fin 7 → ℕ, ∑ i, x i * (2*x i^2+1) / 3 = n :=
  Series.oeis_iff.mp (a282349 reg cov)

theorem exceptions_exact (reg : Transfer.Remaining) (cov : Cover.Remaining) :
    exceptions.card = 85 ∧ ∀ n : ℕ, 0 < n → (n ∈ exceptions ↔ ¬Positive 7 n) :=
  positive_exceptions (Transfer.jonesPall_iff.mpr reg) (Cover.h3_iff.mpr cov)

/-- Padding a representation with zeros preserves the value. -/
theorem pad {k j n : ℕ} (h : k ≤ j)
    (p : ∃ t : Fin k → ℕ, n = ∑ i, octahedral (t i)) :
    ∃ t : Fin j → ℕ, n = ∑ i, octahedral (t i) := by
  induction j, h using Nat.le_induction with
  | base => exact p
  | succ j _ ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨Fin.cons 0 t,?_⟩
    rw [Fin.sum_univ_succ]
    simpa only [Fin.cons_zero, Fin.cons_succ, show octahedral 0=0 by rfl, zero_add] using ht

theorem seventeen (k : ℕ) :
    (∃ t : Fin k → ℕ, 17 = ∑ i, octahedral (t i)) ↔ 7 ≤ k := by
  constructor
  · intro h
    by_contra! h'
    exact six_fail (pad (by omega : k ≤ 6) h)
  · exact fun h => pad h (finite_checked 17 (by decide)).1

theorem optimal_count (reg : Transfer.Remaining) (cov : Cover.Remaining) (k : ℕ) :
    (∀ n : ℕ, ∃ t : Fin k → ℕ, n = ∑ i, octahedral (t i)) ↔ 7 ≤ k :=
  ⟨fun h => (seventeen k).mp (h 17),fun h n => pad h (seven reg cov n)⟩

theorem optimal_threshold (reg : Transfer.Remaining) (cov : Cover.Remaining) (N : ℕ) :
    (∀ n : ℕ, N ≤ n → Positive 7 n) ↔ 251 ≤ N := by
  constructor
  · intro h
    by_contra! hn
    exact sharp (h 250 (by omega))
  · exact fun h n hn => positive reg cov n (h.trans hn)

end Octahedral.Reduced
