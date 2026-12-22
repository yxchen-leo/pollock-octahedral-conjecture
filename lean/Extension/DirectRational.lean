import DirectFilter
import PaperFinite

/-!
Equations for the auxiliary rational M_* (with either sign), the
partition of its denominator and the coordinates at the odd primes.
The executable tests use cross-multiplied integers.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Octahedral.Direct

open Grid Transfer

def Pq (x : ℚ) := (2*x^3+x)/3

theorem signed_Pq (x : ℤ) : Pq x = Paper.signedP x := by
  rw [Pq,div_eq_iff (by decide : (3:ℚ) ≠ 0),mul_comm _ (3:ℚ)]
  exact_mod_cast (Paper.scale_signed x).symm

def aux (x e j W v q f g i : ℚ) :=
  (Pq x-8*(W*v)*e-Pq (x-j*W)-
    2*(Pq (f*q*W)+Pq (g*q*W)+Pq (i*q*W)))/(4*q*W)

def direct (x e j W v q U D : ℚ) :=
  -24*v*e+j*(6*x^2+1)-2*U*q-6*x*j^2*W+(2*j^3-4*D*q^3)*W^2

theorem direct_formula {W q : ℚ} (hw : W≠0) (hq : q≠0) (x e j v f g i : ℚ) :
    12*q*aux x e j W v q f g i = direct x e j W v q (f+g+i) (f^3+g^3+i^3) := by
  unfold direct aux Pq
  field_simp
  ring

theorem direct_denominator {W q : ℤ} (hw : W≠0) (hq : q≠0) (x e j v f g i : ℤ) :
    ∃ a : ℤ, 12*(q:ℚ)*aux x e j W v q f g i = a := by
  refine ⟨-24*v*e+j*(6*x^2+1)-2*(f+g+i)*q-6*x*j^2*W+
    (2*j^3-4*(f^3+g^3+i^3)*q^3)*W^2,?_⟩
  rw [direct_formula (by exact_mod_cast hw) (by exact_mod_cast hq)]
  unfold direct
  push_cast
  rfl

def oddValue (U D q j v L G H : ℚ) :=
  v/4*L+(j-2*U*q)/4*G-j^2/(2*v)*H+j/2*H^2+
  (j-2*U*q+2*(j^3-2*D*q^3)/v^2)/12

theorem odd_formula {W q v : ℚ} (hw : W≠0) (hq : q≠0) (hv : v≠0)
    (x e j f g i : ℚ) :
    let S := W*v
    q*aux x e j W v q f g i / S^2 = oddValue (f+g+i) (f^3+g^3+i^3) q j v
      (-8*e/S^2) ((1/S^2-1)/3) (x/S) := by
  intro S
  rw [show q * aux x e j W v q f g i =
      direct x e j W v q (f+g+i) (f^3+g^3+i^3)/12 by
      rw [eq_div_iff (by decide : (12:ℚ)≠0),← direct_formula hw hq]
      ring]
  unfold S direct oddValue
  field_simp
  ring

theorem odd_integer_num {v : ℤ} (hv : v≠0) (U D q j L G H : ℤ) :
    12*(v:ℚ)^2*oddValue U D q j v L G H = num U D q j v L G H := by
  have v0 : (v:ℚ)≠0 := by exact_mod_cast hv
  unfold oddValue num
  push_cast
  field_simp
  ring

end Octahedral.Direct
