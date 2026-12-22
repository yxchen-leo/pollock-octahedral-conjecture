import DirectParams
import GridTwo

/-!
Clear the denominator 12 v² from the odd-prime polynomial T.
The same equality works for the 3-adic and 5-adic tests. The two
precision lemmas use no division by a nonunit in a residue ring.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Direct

open Grid Transfer

def left (j v L G H : ℕ) :=
  3*L*v^3 + (1+3*G+6*H^2)*j*v^2 + 2*j^3

def right (f : Triple) (q j v G H : ℕ) :=
  (1+3*G)*(2*tot f*q)*v^2 + 6*H*j^2*v + 4*cubes f*q^3

def Test (f : Triple) (q j v L G H m u : ℕ) : Prop :=
  left j v L G H ≡ right f q j v G H + 12*v^2*q*u [MOD m]

theorem extend_test {f : Triple} {q j v L G H L' G' H' M m u : ℕ}
    (h : Test f q j v L G H m u) (hm : m ∣ 3*M)
    (hl : L ≡ L' [MOD M]) (hg : G ≡ G' [MOD M]) (hh : H ≡ H' [MOD M]) :
    Test f q j v L' G' H' m u := by
  have l := (hl.mul_left' 3).of_dvd hm
  have g := ((hg.mul_left' 3).of_dvd hm).add_left 1
  have r : 6*H ≡ 6*H' [MOD m] := by
    rw [show (6:ℕ)=2*3 by decide,mul_assoc,mul_assoc]
    exact ((hh.mul_left' 3).of_dvd hm).mul_left 2
  have s : 6*H^2 ≡ 6*H'^2 [MOD m] := by
    rw [show (6:ℕ)=2*3 by decide,mul_assoc,mul_assoc]
    exact (((hh.pow 2).mul_left' 3).of_dvd hm).mul_left 2
  have a : left j v L G H ≡ left j v L' G' H' [MOD m] :=
    ((l.mul_right _).add (((g.add s).mul_right _).mul_right _)).add_right _
  have b : right f q j v G H ≡ right f q j v G' H' [MOD m] :=
    (((g.mul_right _).mul_right _).add ((r.mul_right _).mul_right _)).add_right _
  exact (a.symm.trans h).trans (b.add_right _)

theorem odd_pass {f : Triple} {q j v L G H S X E W m u : ℕ}
    (c : Coordinates S X E L G H) (hv : W*v=radius)
    (hm : m ∣ modulus) (h : Test f q j v L G H m u) :
    Pass f q j v (W*S) X E m (u*(radius*S)^2) := by
  let T := W*S
  have he : v*T = radius*S := by rw [← hv,mul_comm W v,mul_assoc]
  have hc := c.constant.of_dvd hm
  have hp := c.inv.of_dvd hm
  have hx := c.linear.of_dvd hm
  rw [← he] at hc hp hx ⊢
  change lhs j T X ≡ rhs f q j v T X E + 12*q*(u*(v*T)^2) [MOD m]
  unfold Test left right at h
  unfold lhs rhs
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  have a := (ZMod.natCast_eq_natCast_iff ..).mpr hc
  have b := (ZMod.natCast_eq_natCast_iff ..).mpr hp
  have d := (ZMod.natCast_eq_natCast_iff ..).mpr hx
  have e := (ZMod.natCast_eq_natCast_iff ..).mpr h
  push_cast at a b d e ⊢
  linear_combination (T:ZMod m)^2 * e - 3*v*a - ((j:ZMod m)-2*tot f*q)*b -
    (6*(j:ZMod m)*(H*(v*(T:ZMod m))+X)-6*(j:ZMod m)^2*T)*d

theorem two_pass {f : Triple} {q j v S X E W i u : ℕ}
    (even : S%2=0) (par : 2 ∣ j) (h1 : 2^i ∣ 2*v) (h2 : 2^i ∣ 4*W)
    (bin : j*(6*X^2+1) ≡ (2*tot f+12*u)*q [MOD 4*2^i]) :
    Pass f q j v (W*S) X E (4*2^i) u := by
  obtain ⟨a,b,c,d⟩ := drop_terms (X:=X) (E:=E) (D:=cubes f*q^3)
    (Nat.dvd_of_mod_eq_zero even) par h1 h2
  rw [← mul_assoc 4] at d
  have small := ((Nat.modEq_zero_iff_dvd.mpr a).add
    (Nat.modEq_zero_iff_dvd.mpr b)).add (Nat.modEq_zero_iff_dvd.mpr d)
  have hi := (small.add_right (2*tot f*q)).add_right (12*q*u)
  unfold Pass lhs rhs
  refine (bin.add (Nat.modEq_zero_iff_dvd.mpr c)).trans (Nat.ModEq.trans ?_ hi.symm)
  convert Nat.ModEq.refl ((2*tot f+12*u)*q) (n:=4*2^i) using 1 <;> ring

end Octahedral.Direct
