import OctahedralFinite
import OctahedralLarge

set_option autoImplicit false

namespace Octahedral

/-- The full positive conclusion conditional on three separate inputs. -/
theorem all_positive (five : PositiveFive) (reg : H2) (cov : H3)
    (n : ℕ) (hn : 251 ≤ n) : Positive 7 n := by
  by_cases h : n < 1208925819614629174706176
  · exact finite_positive five n hn (by omega)
  exact large_pos reg cov n (by omega)

/-- The original conjecture with zero allowed, under the same inputs. -/
theorem all_nonnegative (five : PositiveFive) (reg : H2) (cov : H3) (n : ℕ) :
    ∃ t : Fin 7 → ℕ, n = ∑ j, octahedral (t j) := by
  by_cases h : n ≤ 250
  · exact small_zero h
  obtain ⟨t,_,ht⟩ := all_positive five reg cov n (by omega)
  exact ⟨t,ht⟩

end Octahedral
