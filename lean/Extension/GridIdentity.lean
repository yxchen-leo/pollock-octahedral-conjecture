import GridRoots

/-!
Algebraic identity behind the three-adic arm test. The parameter at
the root is r. The trial is n = v*r+q*t. The precision of Y and p
can be lower than that of r because of the two vanishing factors.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer

set_option maxHeartbeats 3600000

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

private theorem cube3 (a : ℕ) : a^3 ≡ a [MOD 3] := by
  have h := Nat.mod_modEq a 3
  refine (h.symm.pow 3).trans (Nat.ModEq.trans ?_ h)
  have t : a%3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases a%3 <;> decide

theorem cubes_low (f : Triple) : cubes f ≡ tot f [MOD 3] :=
  ((cube3 f.1).add (cube3 f.2.1)).add (cube3 f.2.2)

theorem test_precision_zero {f : Triple} {t : ℕ} (ht : t ≡ 2*tot f [MOD 3])
    (v q p Y m : ℕ) :
    v*v*(t*p+6*t*Y*Y)+2*q*q*t*t*t ≡
      v*v*(2*tot f*p+12*m)+6*v*q*t*t*Y+4*q*q*cubes f [MOD 3] := by
  have ht3 : t^3 ≡ 2*cubes f [MOD 3] :=
    ((cube3 t).trans ht).trans ((cubes_low f).symm.mul_left 2)
  have h6 (a : ℕ) : 6*a ≡ 0 [MOD 3] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by decide) a)
  have h12 : 12*m ≡ 0 [MOD 3] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by decide) m)
  have h := ((ht.mul_right p).add ((h6 (t*Y*Y)).trans h12.symm)).mul_left (v*v)
  have e := (h.add ((h6 (v*q*t*t*Y)).symm)).add (ht3.mul_left (2*q*q))
  convert e using 1 <;> ring

end Octahedral.Grid
