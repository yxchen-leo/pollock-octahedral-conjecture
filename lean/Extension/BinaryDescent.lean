import SplitTransfer

/-!
Signed representatives and an elementary norm descent at three.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Octahedral.Binary
open Transfer

theorem signed {a b c n : ℕ} (x y z : ℤ)
    (eq : (n:ℤ) = a*x^2 + b*y^2 + c*z^2) :
    Represented (a,b,c) n := by
  refine ⟨x.natAbs, y.natAbs, z.natAbs, Int.ofNat_inj.mp ?_⟩
  simpa only [val, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq] using eq

theorem toSigned {a b c n : ℕ} (r : Represented (a,b,c) n) :
    ∃ x y z : ℤ, (n:ℤ) = a*x^2 + b*y^2 + c*z^2 := by
  obtain ⟨x,y,z,rfl⟩ := r
  exact ⟨x,y,z,by simp only [val, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]⟩

theorem embedding {f g : Triple} (M : Mat) (hm : isMap g f 1 1 M = true)
    {n : ℕ} (loc : Local f n) : Local g n := by
  intro m h
  obtain ⟨x,y,z,e⟩ := loc m h
  have eq := isMap_sound hm x y z
  rw [one_mul, one_mul] at eq
  exact ⟨_,_,_,eq ▸ (show val f x y z ≡ n [MOD m] from e)⟩

theorem sq3 (x : ℤ) : (x%3 = 0 ∧ x^2%3 = 0) ∨ (x%3 ≠ 0 ∧ x^2%3 = 1) := by
  have e := (Int.mod_modEq x 3).pow 2
  unfold Int.ModEq at e
  have h : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
  rcases h with h|h|h <;> rw [h] at e <;> norm_num at e <;> omega

theorem sq4 (x : ℤ) : x^2%4 = x%2 := by
  have e := (Int.mod_modEq x 4).pow 2
  unfold Int.ModEq at e
  have h : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases h with h|h|h|h <;> rw [h] at e <;> norm_num at e <;> omega

/-- A nonzero value of the binary form has a representation primitive at 3.
Multiplication by either conjugate of 1 + 2√(-2) restores the factor 9. -/
theorem primitive3 (x y : ℤ) (hn : 0 < x^2 + 2*y^2) :
    ∃ a b : ℤ, x^2 + 2*y^2 = a^2 + 2*b^2 ∧ (a%3 ≠ 0 ∨ b%3 ≠ 0) := by
  by_cases h : x%3 ≠ 0 ∨ y%3 ≠ 0
  · exact ⟨x,y,rfl,h⟩
  push Not at h
  obtain ⟨u,hu⟩ := Int.dvd_iff_emod_eq_zero.mpr h.1
  obtain ⟨v,hv⟩ := Int.dvd_iff_emod_eq_zero.mpr h.2
  have e : x^2 + 2*y^2 = 9 * (u^2 + 2*v^2) := by rw [hu,hv]; ring
  obtain ⟨a,b,he,ha⟩ := primitive3 u v (by omega)
  rw [e, he]
  by_cases hp : (a+4*b)%3 = 0
  · exact ⟨a-4*b,2*a+b, by ring, by omega⟩
  · exact ⟨a+4*b,2*a-b, by ring, Or.inl hp⟩
termination_by (x^2 + 2*y^2).toNat
decreasing_by omega

end Octahedral.Binary
