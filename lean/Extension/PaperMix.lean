import PaperRegular

/-! A counterexample to choosing a different substitution at each prime. -/
set_option autoImplicit false
namespace Octahedral.Paper

open Profiles

theorem mixed_profiles :
    Grid.Matches ⟨(4,6,9),0,0,0⟩ ⟨2,(2,3,18),(1,1,2)⟩ ∧
    Grid.Matches ⟨(6,9,4),0,0,0⟩ ⟨3,(2,3,12),(1,1,3)⟩ ∧
    AllLifts 4 6 36 2187 243 1 ∧ AllLifts 4 6 36 125 5 1 ∧
    AllLifts 6 9 36 4096 256 1 ∧
    ¬∃ x y z : ℤ, 1 = 4*x^2+6*y^2+9*z^2 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold Grid.Matches
    decide +kernel
  · unfold Grid.Matches
    decide +kernel
  · intro t ht
    obtain ⟨y,hy⟩ := square_lift Nat.prime_three (by decide : ¬3∣4)
      ((show 0+4 ≡ 1 [MOD 3^eps 3] by decide).trans (ht.symm.of_dvd (by decide))) 7
    refine ⟨y,0,0,?_⟩
    rw [show 4*y^2+6*0^2+36*0^2=0+4*y^2 by ring]
    exact hy
  · intro t ht
    obtain ⟨y,hy⟩ := square_lift (by decide : Nat.Prime 5) (by decide : ¬5∣16)
      ((show 0+16 ≡ 1 [MOD 5^eps 5] by decide).trans (ht.symm.of_dvd (by decide))) 3
    refine ⟨2*y,0,0,?_⟩
    rw [show 4*(2*y)^2+6*0^2+36*0^2=0+16*y^2 by ring]
    exact hy
  · intro t ht
    obtain ⟨y,hy⟩ := square_lift Nat.prime_two (by decide : ¬2∣9)
      ((show 0+9 ≡ 1 [MOD 2^eps 2] by decide).trans (ht.symm.of_dvd (by decide))) 12
    refine ⟨0,y,0,?_⟩
    rw [show 6*0^2+9*y^2+36*0^2=0+9*y^2 by ring]
    exact hy
  · rintro ⟨x,y,z,h⟩
    have e : z^2=0 := by
      have := sq_nonneg x
      have := sq_nonneg y
      have := sq_nonneg z
      omega
    rw [e] at h
    omega

end Octahedral.Paper
