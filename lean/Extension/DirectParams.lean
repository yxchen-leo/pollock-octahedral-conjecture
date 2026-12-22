import GridPoint

/-!
A simultaneous choice of the paper's L,G,H modulo 3^19 and 5.
All divisions are expressed as integer congruences.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Octahedral.Direct

def radius : ℕ := 33554432
def modulus : ℕ := 3^19*5

structure Coordinates (S X E L G H : ℕ) : Prop where
  cp3 : Nat.Coprime (radius*S) 3
  cp5 : Nat.Coprime (radius*S) 5
  constant : L*(radius*S)^2+8*E ≡ 0 [MOD modulus]
  inv : (1+3*G)*(radius*S)^2 ≡ 1 [MOD modulus]
  linear : H*(radius*S) ≡ X [MOD modulus]
  atFive : G%5 < 2

private theorem cp_radius {p S : ℕ} (hp : p.Prime) (h0 : Nat.Coprime radius p)
    (hS : S%p≠0) : Nat.Coprime (radius*S) p := by
  apply h0.mul_left
  rcases Nat.coprime_or_dvd_of_prime hp S with h|h
  · exact h.symm
  · exact (hS (Nat.mod_eq_zero_of_dvd h)).elim

theorem coordinates {S : ℕ} (h3 : S%3 ≠ 0) (h5 : S%5 ≠ 0) (X E : ℕ) :
    ∃ L G H : ℕ, Coordinates S X E L G H := by
  have cp3 := cp_radius Nat.prime_three (by decide) h3
  have cp5 := cp_radius (by decide : Nat.Prime 5) (by decide) h5
  let _ : NeZero modulus := ⟨by decide⟩
  let T := radius*S
  let I := ((T : ZMod modulus)⁻¹).val
  have co : Nat.Coprime T modulus := (cp3.pow_right 19).mul_right cp5
  have e : I*T ≡ 1 [MOD modulus] := by
    rw [mul_comm]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,Nat.cast_one]
    exact ZMod.mul_val_inv co
  have unit {p : ℕ} (hd : p ∣ modulus) (hp : 1<p) : I%p ≠ 0 := by
    intro u
    have h := (show I ≡ 0 [MOD p] from u).mul_right T
    rw [zero_mul] at h
    have g : 0%p=1%p := h.symm.trans (e.of_dvd hd)
    rw [Nat.zero_mod,Nat.mod_eq_of_lt hp] at g
    contradiction
  have k3 := unit (p:=3) (by decide) (by decide)
  have k5 := unit (p:=5) (by decide) (by decide)
  have v3 : I^2%3=1 := by
    have e3 : I^2%3=(I%3)^2%3 := ((Nat.mod_modEq I 3).pow 2).symm
    rw [e3]
    have h := Nat.mod_lt I (by decide : 0<3)
    interval_cases I%3 <;> first | decide | omega
  have v5 : I^2%5=1 ∨ I^2%5=4 := by
    have e5 : I^2%5=(I%5)^2%5 := ((Nat.mod_modEq I 5).pow 2).symm
    rw [e5]
    have h := Nat.mod_lt I (by decide : 0<5)
    interval_cases I%5 <;> first | decide | omega
  let G := I^2/3
  have eq : 1+3*G = I^2 := by unfold G; omega
  have hi : (1+3*G)*T^2 ≡ 1 [MOD modulus] := by
    rw [eq,← mul_pow]
    simpa only [one_pow] using e.pow 2
  let B := 8*E*(modulus-1)
  refine ⟨B*(1+3*G),G,X*I,cp3,cp5,?_,hi,?_,by omega⟩
  · change B*(1+3*G)*T^2+8*E ≡ 0 [MOD modulus]
    rw [mul_assoc]
    apply ((hi.mul_left B).add_right (8*E)).trans
    rw [mul_one,show B+8*E=8*E*modulus by
      unfold B; rw [← Nat.mul_succ]; rfl]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  · rw [mul_assoc]
    simpa only [mul_one] using e.mul_left X

end Octahedral.Direct
