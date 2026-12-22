import RegularTransfer
import ThreeSquaresLib.Main

set_option autoImplicit false

namespace Octahedral

/-- The three-squares obstruction is detected by a single positive modulus. -/
theorem three_obstruction (a b : ℕ) :
    ¬ HasMod 1 1 1 (4^a * (8*b+7)) (4^a * 8) := by
  rintro ⟨x,y,z,h⟩
  simp only [one_mul] at h
  have hp : 0 < (4 : ℕ)^a := by positivity
  have hd : 4^a ∣ x^2+y^2+z^2 :=
    ((h.of_dvd (dvd_mul_right _ _)).dvd_iff (dvd_refl _)).mpr (dvd_mul_right _ _)
  obtain ⟨u, hu⟩ := hd
  rw [hu] at h
  have hr : u ≡ 8*b+7 [MOD 8] := Nat.ModEq.mul_left_cancel' hp.ne' h
  unfold Nat.ModEq at hr
  have hsum : ∃ i j k : ℕ, i^2+j^2+k^2 = 4^a * u := ⟨x,y,z,hu⟩
  exact (ThreeSquares.sum_three_sq_iff _).mp hsum ⟨a,u/8, by
    rw [show 8*(u/8)+7 = u by omega]⟩

/-- The (1,1,1) entry of the table, without a regularity assumption. -/
theorem three_regular : DiagonalRegular 1 1 1 := by
  intro t loc
  obtain ⟨x,y,z,he⟩ := (ThreeSquares.sum_three_sq_iff t).mpr (by
    rintro ⟨a,b,rfl⟩
    exact three_obstruction a b (loc _ (by positivity)))
  exact ⟨x,y,z,by simpa only [one_mul] using he.symm⟩

end Octahedral
