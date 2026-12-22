import GridIdentity

/-! Undo normalization at three in a residue ring of the requisite size. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


private theorem vanish_p {q g K t u P p : ℕ} (hK : K=q*g)
    (ht : t ≡ 2*u [MOD 3]) (hp : P ≡ p [MOD g]) :
    (q : ZMod (3*K)) * (t-2*(u : ZMod (3*K))) * (P-(p : ZMod (3*K))) = 0 := by
  have a := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr ht.symm)
  have b := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hp.symm)
  have e : ((↑(3*K : ℕ)) : ℤ) ∣
      (q : ℤ) * ((t : ℤ)-↑(2*u : ℕ)) * ((P : ℤ)-p) := by
    rw [hK,Nat.cast_mul,Nat.cast_mul]
    rw [mul_left_comm (↑(3:ℕ) : ℤ) (q:ℤ),mul_assoc (q:ℤ) ((t : ℤ)-↑(2*u : ℕ))]
    exact mul_dvd_mul (dvd_refl (q:ℤ)) (mul_dvd_mul a b)
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr e
  push_cast at h
  exact h

private theorem vanish_y {q g K H r Y : ℕ} (hK : K=q*g)
    (hh : H ≡ r+Y [MOD g]) :
    3*(q : ZMod (3*K)) * (H-(r : ZMod (3*K))-Y) = 0 := by
  have e : 3*q*H ≡ 3*q*(r+Y) [MOD 3*K] := by
    rw [hK,← mul_assoc]
    exact hh.mul_left' _
  have h := (ZMod.natCast_eq_natCast_iff ..).mpr e
  push_cast at h
  linear_combination h

theorem undo_three {f : Triple} {q g K t n v T X E P H r Y p m : ℕ}
    (hK : K=q*g) (hm : 3*K ∣ modulus3) (hv : Nat.Coprime v modulus3)
    (inv : P*(v*T)^2 ≡ 1 [MOD modulus3]) (fixed : H*(v*T) ≡ X [MOD modulus3])
    (hr : IsRoot P H E r) (hn : n ≡ v*r+q*t [MOD 3*K])
    (ht : t ≡ 2*tot f [MOD 3]) (hp : P ≡ p [MOD g]) (hh : H ≡ r+Y [MOD g])
    (test : v*v*(t*p+6*t*Y*Y)+2*q*q*t*t*t ≡
      v*v*(2*tot f*p+12*m)+6*v*q*t*t*Y+4*q*q*cubes f [MOD 3*g]) :
    Pass f q n v T X E (3*q*g) (m*(v*T)^2) := by
  have t' := test.mul_left' q
  rw [show q*(3*g)=3*K by rw [hK]; ring] at t'
  have te := (ZMod.natCast_eq_natCast_iff ..).mpr t'
  have i := (ZMod.natCast_eq_natCast_iff ..).mpr (inv.of_dvd hm)
  have hx := (ZMod.natCast_eq_natCast_iff ..).mpr (fixed.of_dvd hm)
  have rt := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.of_dvd hm hr)
  have zn := (ZMod.natCast_eq_natCast_iff ..).mpr hn
  push_cast at te i hx rt zn
  have hunit : IsUnit (v : ZMod (3*K)) :=
    (ZMod.isUnit_iff_coprime ..).mpr (hv.of_dvd_right hm)
  unfold Pass lhs rhs
  rw [mul_assoc 3 q g,← hK]
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  exact arm_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hunit i hx rt zn
    (vanish_p hK ht hp) (vanish_y hK hh) te

end Octahedral.Grid
