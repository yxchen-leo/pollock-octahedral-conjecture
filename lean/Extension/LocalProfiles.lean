import RegularTransfer

set_option autoImplicit false

namespace Octahedral.Profiles

/-- Every lift of a low class is attained, at the fixed high modulus. -/
def AllLifts (A B C d m r : ℕ) :=
  ∀ t : ℕ, t ≡ r [MOD m] → HasMod A B C t d

theorem allLifts_iff {A B C d m r : ℕ} (hd : 0 < d) (hm : m ∣ d) :
    AllLifts A B C d m r ↔
    ∀ t : ℕ, t < d → t%m = r%m →
      ∃ x y z : ℕ, x<d ∧ y<d ∧ z<d ∧ (A*x^2+B*y^2+C*z^2)%d = t := by
  constructor
  · intro h t ht he
    obtain ⟨x,y,z,hx⟩ := h t he
    refine ⟨x%d,y%d,z%d,Nat.mod_lt _ hd,Nat.mod_lt _ hd,Nat.mod_lt _ hd,?_⟩
    have a := ((((Nat.mod_modEq x d).pow 2).mul_left A).add
      (((Nat.mod_modEq y d).pow 2).mul_left B)).add (((Nat.mod_modEq z d).pow 2).mul_left C)
    exact Eq.trans (show _ % d = t % d from a.trans hx) (Nat.mod_eq_of_lt ht)
  · intro h t ht
    obtain ⟨x,y,z,_,_,_,he⟩ := h (t%d) (Nat.mod_lt _ hd) (((Nat.mod_modEq _ d).of_dvd hm).trans ht)
    exact ⟨x,y,z,he⟩

theorem refine_class {A B C d m r m' r' : ℕ} (h : AllLifts A B C d m r)
    (hm : m ∣ m') (hr : r' ≡ r [MOD m]) : AllLifts A B C d m' r' :=
  fun t ht => h t ((ht.of_dvd hm).trans hr)

theorem square_unit {A B C d m r u : ℕ} (hm : m ∣ d)
    (hu : Nat.Coprime u d) :
    AllLifts A B C d m (r*u^2) ↔ AllLifts A B C d m r := by
  let v := ((u : ZMod d)⁻¹).val
  have hv : u*v ≡ 1 [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,Nat.cast_one]
    exact ZMod.mul_val_inv hu
  have eq (t : ℕ) : t*u^2*v^2 ≡ t [MOD d] := by
    rw [mul_assoc, ← mul_pow]
    simpa using (hv.pow 2).mul_left t
  constructor
  · intro h t ht
    obtain ⟨x,y,z,e⟩ := scale_mod (h _ (ht.mul_right (u^2))) v
    exact ⟨x,y,z,e.trans (eq _)⟩
  · intro h t ht
    have he := (ht.mul_right (v^2)).trans ((eq r).of_dvd hm)
    obtain ⟨x,y,z,e⟩ := scale_mod (h _ he) u
    rw [mul_right_comm t] at e
    exact ⟨x,y,z,e.trans (eq _)⟩

/-- Proof of the counterexample in Section 3. The two compatible forms
pass different primes, while neither works at all primes. -/
theorem mixed_witness :
    AllLifts 4 6 36 2187 243 1 ∧ AllLifts 4 6 36 125 5 1 ∧
    AllLifts 6 9 36 4096 256 1 ∧ ¬AllLifts 4 6 36 4096 256 1 ∧
    ¬AllLifts 6 9 36 2187 243 1 ∧
    ¬∃ x y z : ℕ, 1 = 4*x^2+6*y^2+9*z^2 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    have low : 0+4 ≡ t [MOD 3^eps 3] :=
      (show 0+4 ≡ 1 [MOD 3] by decide).trans (ht.symm.of_dvd (by decide))
    obtain ⟨x,hx⟩ := square_lift Nat.prime_three (by decide : ¬ 3 ∣ 4) low 7
    exact ⟨x,0,0,by simpa using hx⟩
  · intro t ht
    have low : 0+16 ≡ t [MOD 5^eps 5] :=
      (show 0+16 ≡ 1 [MOD 5] by decide).trans ht.symm
    obtain ⟨x,hx⟩ := square_lift (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 16) low 3
    refine ⟨2*x,0,0,?_⟩
    rw [show 4*(2*x)^2+6*0^2+36*0^2 = 0+16*x^2 by ring]
    exact hx
  · intro t ht
    have low : 0+9 ≡ t [MOD 2^eps 2] :=
      (show 0+9 ≡ 1 [MOD 8] by decide).trans (ht.symm.of_dvd (by decide))
    obtain ⟨y,hy⟩ := square_lift Nat.prime_two (by decide : ¬ 2 ∣ 9) low 12
    exact ⟨0,y,0,by simpa using hy⟩
  · intro h
    obtain ⟨x,y,z,he⟩ := h 1 (Nat.ModEq.refl _)
    unfold Nat.ModEq at he
    omega
  · intro h
    obtain ⟨x,y,z,he⟩ := h 1 (Nat.ModEq.refl _)
    unfold Nat.ModEq at he
    omega
  · rintro ⟨x,y,z,he⟩
    omega

end Octahedral.Profiles
