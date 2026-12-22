import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1

-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H2
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Adapted from GridIdentity and GridNormalize. The quotient can be negative.
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/01ded071c0dcc02a7be22ce56c660b59c63e7eb1/lean/Extension

namespace PollockUndo

def modulus3 : ℕ := 3^19

set_option maxHeartbeats 3600000 in
theorem arm_identity {F : Type} [CommRing F]
    (v q n r X E T U D P H Y p t m : F)
    (unit : IsUnit v)
    (inv : P*(v*T)^2=1) (fixed : H*(v*T)=X)
    (root : (P+6*H^2)*r+2*r^3=6*H*r^2+24*P*E)
    (split : n=v*r+q*t)
    (cp : q*(t-2*U)*(P-p)=0)
    (cy : 3*q*(H-r-Y)=0)
    (test : q*(v*v*(t*p+6*t*Y*Y)+2*q*q*t*t*t) =
      q*(v*v*(2*U*p+12*m)+6*v*q*t*t*Y+4*q*q*D)) :
    n*(6*X^2+1)+2*n^3*T^2 =
      24*v*E+6*X*n^2*T+4*D*q^3*T^2+2*U*q+12*q*(m*(v*T)^2) := by
  let B := n*(P+6*H^2)*v^2 + 2*n^3 - 24*P*E*v^3 - 6*H*n^2*v -
    4*D*q^3 - 2*U*q*v^2*P
  have ev : B = 12*q*v^2*m := by
    unfold B
    rw [split]
    linear_combination v^3*root + v^2*cp + (2*v^2*t*(H-r+Y)-2*v*q*t^2)*cy + test
  have norm : v^2 * (n*(6*X^2+1)+2*n^3*T^2 -
      (24*v*E+6*X*n^2*T+4*D*q^3*T^2+2*U*q)) = (v*T)^2 * B := by
    unfold B
    rw [← fixed]
    linear_combination (24*v^3*E+2*U*q*v^2-n*v^2)*inv
  apply (unit.pow 2).mul_left_cancel
  rw [ev] at norm
  linear_combination norm

set_option maxHeartbeats 3600000 in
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

set_option maxHeartbeats 3600000 in
private theorem vanish_y {q g K H r Y : ℕ} (hK : K=q*g)
    (hh : H ≡ r+Y [MOD g]) :
    3*(q : ZMod (3*K)) * (H-(r : ZMod (3*K))-Y) = 0 := by
  have e : 3*q*H ≡ 3*q*(r+Y) [MOD 3*K] := by
    rw [hK,← mul_assoc]
    exact hh.mul_left' _
  have h := (ZMod.natCast_eq_natCast_iff ..).mpr e
  push_cast at h
  linear_combination h

set_option maxHeartbeats 3600000 in
theorem undo_three {U D : ℕ} {q g K t n v T X E P H r Y p m : ℕ}
    (hK : K=q*g) (hm : 3*K ∣ modulus3) (hv : Nat.Coprime v modulus3)
    (inv : P*(v*T)^2 ≡ 1 [MOD modulus3]) (fixed : H*(v*T) ≡ X [MOD modulus3])
    (hr : (P+6*H^2)*r+2*r^3 ≡ 6*H*r^2+24*P*E [MOD modulus3]) (hn : n ≡ v*r+q*t [MOD 3*K])
    (ht : t ≡ 2*U [MOD 3]) (hp : P ≡ p [MOD g]) (hh : H ≡ r+Y [MOD g])
    (test : v*v*(t*p+6*t*Y*Y)+2*q*q*t*t*t ≡
      v*v*(2*U*p+12*m)+6*v*q*t*t*Y+4*q*q*D [MOD 3*g]) :
    n*(6*X^2+1)+2*n^3*T^2 ≡ 24*v*E+6*X*n^2*T+4*D*q^3*T^2+
      2*U*q+12*q*(m*(v*T)^2) [MOD 3*q*g] := by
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
  rw [mul_assoc 3 q g,← hK]
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  exact arm_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hunit i hx rt zn
    (vanish_p hK ht hp) (vanish_y hK hh) te

end PollockUndo

theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1.H2 := by
  intro W v b n j S X E P H R U D p Y T m hv b13 j5 inv fixed root q hn ht hp hy test
  have dm : 3*(q*3^j) ∣ 3^19 := by
    unfold q
    rw [← pow_add,← pow_succ']
    exact Nat.pow_dvd_pow 3 (by omega)
  have dv : v ∣ 33554432 := ⟨W,by rw [mul_comm]; exact hv.symm⟩
  have cp : v.Coprime PollockUndo.modulus3 :=
    (by decide : Nat.Coprime 33554432 (3^19)).of_dvd_left dv
  have es : v*(W*S) = 33554432*S := by
    rw [← mul_assoc,mul_comm v,hv]
  rw [← es] at inv fixed ⊢
  rw [mul_assoc 3 q] at hn
  exact PollockUndo.undo_three (K:=q*3^j) rfl dm cp inv fixed root hn ht hp hy test
