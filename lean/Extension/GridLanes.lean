import GridBox
import GridRoll

/-!
Carry and borrow bounds for the parallel cubic comparisons. The bit
at index 94 records a nonnegative difference. All fields occupy less
than 96 bits, including on jobs rejected by another test.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


def cmpBase (t : ℕ) := guard + baseY t + baseZ t
def floorBase (t : ℕ) := guard - (baseZ t + side t)
def loBase (t : ℕ) := guard + baseY t ^ 3 - cornerA t ^ 3
def hiBase (t : ℕ) := guard + cornerA t ^ 3 - (baseY t + side t) ^ 3
def twice (t : ℕ) := 3*cornerA t^2
def once (t : ℕ) := 3*cornerA t

def loPlus (t J : ℕ) := loBase t + J*twice t + J*J*J
def loMinus (t J L : ℕ) := J*J*once t + L
def hiPlus (t J U : ℕ) := hiBase t + J*J*once t + U
def hiMinus (t J : ℕ) := J*twice t + J*J*J

def nextTo (J t : ℕ) := cmpBase t - J
def above (J t : ℕ) := floorBase t + J
def cubicLo (J L t : ℕ) := loPlus t J - loMinus t J L
def cubicHi (J U t : ℕ) := hiPlus t J U - hiMinus t J

structure Safe (J L U t : ℕ) : Prop where
  z : baseZ t+side t ≤ guard
  A : cornerA t^3 ≤ guard+baseY t^3
  y : (baseY t+side t)^3 ≤ guard+cornerA t^3
  shift : J ≤ cmpBase t
  loss : loMinus t J L ≤ loPlus t J
  gain : hiMinus t J ≤ hiPlus t J U
  cmp : nextTo J t < 2^96
  low : above J t < 2^96
  bot : cubicLo J L t < 2^96
  top : cubicHi J U t < 2^96

private theorem three_factors {a b c : ℕ}
    (ha : a ≤ 2^29) (hb : b ≤ 2^29) (hc : c ≤ 2^29) :
    a*b*c ≤ 2^87 :=
  (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans (by decide)

private theorem box_cube {x : ℕ} (h : x ≤ 2^29) : x^3 ≤ 2^87 :=
  (Nat.pow_le_pow_left h 3).trans (by decide)

theorem safe {wd : ℕ} (a : Admitted wd) (t : ℕ) :
    Safe (shift wd) (lowLimit wd) (highLimit wd) t := by
  obtain ⟨hj,hl,hu⟩ := limits_bound a
  obtain ⟨hl0,hz0,_,hl1,hz1,hc⟩ := coords t
  have cy := box_cube (show baseY t ≤ 2^29 by omega)
  have cy' := box_cube hl1
  have ca := box_cube hc
  have cj := three_factors hj hj hj
  have cx : shift wd * twice t ≤ 3*2^87 := by
    rw [twice,show shift wd * (3*cornerA t^2) = 3*(shift wd*cornerA t*cornerA t) by ring]
    exact Nat.mul_le_mul_left _ (three_factors hj hc hc)
  have cz : shift wd * shift wd * once t ≤ 3*2^87 := by
    rw [once,show shift wd*shift wd*(3*cornerA t) = 3*(shift wd*shift wd*cornerA t) by ring]
    exact Nat.mul_le_mul_left _ (three_factors hj hj hc)
  constructor <;>
    simp only [cubicLo,cubicHi,above,nextTo,cmpBase,floorBase,loPlus,loMinus,hiPlus,
      hiMinus,loBase,hiBase,guard_eq] <;> omega

private theorem above_guard {n : ℕ} (h : n.testBit 94) : guard ≤ n := by
  rw [guard_eq]
  by_contra! lt
  rw [Nat.testBit_lt_two_pow lt] at h
  contradiction

private theorem cube_sub (A J : ℕ) (h : J ≤ A) :
    (A-J)^3 + J*(3*A^2)+J*J*J = A^3 + J*J*(3*A) := by
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le h
  rw [e,Nat.add_sub_cancel_left]
  ring

theorem unpack_corners {J L U t : ℕ} (s : Safe J L U t)
    (h1 : (nextTo J t).testBit 94) (h2 : (above J t).testBit 94)
    (h3 : (cubicLo J L t).testBit 94) (h4 : (cubicHi J U t).testBit 94) :
    Cover.Corners (baseY t) (baseY t+side t) (baseZ t) (baseZ t+side t) J J L U := by
  have e1 := above_guard h1
  have e2 := above_guard h2
  have e3 := above_guard h3
  have e4 := above_guard h4
  obtain ⟨z,aa,yy,jj,ll,uu,_,_,_,_⟩ := s
  simp only [nextTo,above,cmpBase,floorBase] at e1 e2
  have ub : J ≤ baseY t + baseZ t := by rw [guard_eq] at e1; omega
  have lb : baseZ t + side t ≤ J := by omega
  have r : cornerA t = baseY t+baseZ t+side t := rfl
  have q := cube_sub (cornerA t) J (by omega)
  change (cornerA t-J)^3 + J*twice t + J*J*J = cornerA t^3+J*J*once t at q
  simp only [cubicLo,cubicHi,loPlus,loMinus,hiPlus,hiMinus,loBase,hiBase] at e3 e4 ll uu
  refine ⟨lb,ub,?_,?_⟩
  · rw [show baseY t + (baseZ t + side t) = cornerA t by omega]
    omega
  · rw [show baseY t + side t + baseZ t = cornerA t by omega]
    omega

theorem unpack_region {wd y z t : ℕ} (a : Admitted wd) (inside : Inside t y z)
    (h1 : (nextTo (shift wd) t).testBit 94) (h2 : (above (shift wd) t).testBit 94)
    (h3 : (cubicLo (shift wd) (lowLimit wd) t).testBit 94)
    (h4 : (cubicHi (shift wd) (highLimit wd) t).testBit 94) :
    Region (chosen wd).f (fmin (chosen wd).f) (scale wd) (shift wd) y z := by
  have c := unpack_corners (safe a t) h1 h2 h3 h4
  obtain ⟨l,u⟩ := limits_eq a
  rw [l,u] at c
  exact region_of_corners a.positive (min_le _) (scaled_le a) c
    inside.yl inside.yh inside.zl inside.zh le_rfl le_rfl

end Octahedral.Grid
