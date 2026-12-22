import IntegralRotations

/-!
Congruences for the rotations. In form 1 both even coordinates
change by 2 modulo 4, and in form 2 the last coordinate changes
by 4 modulo 8. In form 3 divisibility by 3 can be transferred
from the odd coordinate to the even one.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Octahedral.Rotation

open Binary

theorem sq8 (x : ℤ) :
    (x%4 = 0 ∧ x^2%8 = 0) ∨ (x%4 = 2 ∧ x^2%8 = 4) ∨
    (x%2 = 1 ∧ x^2%8 = 1) := by
  have e := (Int.mod_modEq x 8).pow 2
  unfold Int.ModEq at e
  have h : x%8 = 0 ∨ x%8 = 1 ∨ x%8 = 2 ∨ x%8 = 3 ∨
      x%8 = 4 ∨ x%8 = 5 ∨ x%8 = 6 ∨ x%8 = 7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> rw [h] at e <;> norm_num at e <;> omega

theorem pair_one {a b c d : ℤ} (h : (a^2+b^2+c^2+d^2)%4 = 3) :
    (a*b+c*d)%2 = 1 := by
  have := sq4 a
  have := sq4 b
  have := sq4 c
  have := sq4 d
  have h' : (a%2 = 0 ∧ b%2 = 1 ∧ c%2 = 1 ∧ d%2 = 1) ∨
      (a%2 = 1 ∧ b%2 = 0 ∧ c%2 = 1 ∧ d%2 = 1) ∨
      (a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 0 ∧ d%2 = 1) ∨
      (a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 1 ∧ d%2 = 0) := by omega
  have hm := ((Int.mod_modEq a 2).mul (Int.mod_modEq b 2)).add
              ((Int.mod_modEq c 2).mul (Int.mod_modEq d 2))
  unfold Int.ModEq at hm
  rw [← hm]
  rcases h' with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩ <;> rw [a,b,c,d] <;> decide

theorem change_four {p b u v w x y z : ℤ} (hp : p%8 = 7)
    (hx : x%2 = 1) (hy : y%2 = 0) (hz : z%2 = 0) (hu : u%2 = 1)
    (he : p*(b-y) = 2*(u*x-v*y+w*z)) : b%4 = (y+2)%4 := by
  have h1 := (show p ≡ -1 [ZMOD 4] by unfold Int.ModEq; omega).mul_right (b-y)
  have h2 := (show u ≡ 1 [ZMOD 2] from hu).mul (show x ≡ 1 [ZMOD 2] from hx)
  have h3 := (show y ≡ 0 [ZMOD 2] from hy).mul_left v
  have h4 := (show z ≡ 0 [ZMOD 2] from hz).mul_left w
  unfold Int.ModEq at h1 h2 h3 h4
  rw [he] at h1
  simp only [mul_zero,one_mul] at h2 h3 h4
  omega

theorem flip_one {q : V} {x y z a b c : ℤ} (hp : norm 1 q%8 = 7)
    (hx : x%2 = 1) (hy : y%2 = 0) (hz : z%2 = 0)
    (hr : Rotates 1 x y z a b c q) :
    b%4 = (y+2)%4 ∧ c%4 = (z+2)%4 := by
  obtain ⟨_,_,hb,hc⟩ := hr
  have h1 : (q.a*q.d+q.b*q.c)%2 = 1 := pair_one (by unfold norm at hp; omega)
  have h2 : (q.b*q.d-q.a*q.c)%2 = 1 := by
    have : (q.b*q.d+q.a*q.c)%2 = 1 := pair_one (by unfold norm at hp; omega)
    omega
  constructor
  · apply change_four (v:=q.b^2+q.d^2) (w:=q.c*q.d-q.a*q.b) hp hx hy hz h1
    unfold B norm at hb
    unfold norm
    linear_combination -hb
  · apply change_four (v:=q.b^2+q.c^2) (w:=q.a*q.b+q.c*q.d) hp hx hz hy h2
    unfold C norm at hc
    unfold norm
    linear_combination -hc


theorem double_odd {a b : ℤ} (ha : a%4 = 2) (hb : b%2 = 1) : (a*b)%4 = 2 := by
  have h := (show a ≡ 2 [ZMOD 4] from ha).mul_right b
  unfold Int.ModEq at h
  omega

theorem pair_two {q : V} (hp : norm 2 q%8 = 7) :
    (q.a*q.b+2*q.c*q.d)%4 = 2 := by
  unfold norm at hp
  have := sq8 q.a
  have := sq8 q.b
  have := sq4 q.c
  have := sq4 q.d
  have h1 : (q.a%4 = 2 ∧ q.b%2 = 1) ∨ (q.b%4 = 2 ∧ q.a%2 = 1) := by omega
  have h2 : q.c%2 = 0 ∨ q.d%2 = 0 := by omega
  have h3 : (q.a*q.b)%4 = 2 := by
    rcases h1 with ⟨h,h'⟩|⟨h,h'⟩
    · exact double_odd h h'
    · rw [mul_comm]; exact double_odd h h'
  have h4 : (q.c*q.d)%2 = 0 := by
    rcases h2 with h|h
    · simpa [Int.ModEq] using (show q.c ≡ 0 [ZMOD 2] from h).mul_right q.d
    · simpa [Int.ModEq] using (show q.d ≡ 0 [ZMOD 2] from h).mul_left q.c
  rw [_root_.mul_assoc (2:ℤ)]
  omega

theorem change_eight {p c u v w x y z : ℤ} (hp : p%8 = 7)
    (hx : x%2 = 0) (hy : y%2 = 1) (hz : z%4 = 0) (hu : u%4 = 2)
    (he : p*(c-z) = 2*(2*w*x+u*y-v*z)) : c%8 = (z+4)%8 := by
  have h1 := (show p ≡ -1 [ZMOD 8] by unfold Int.ModEq; omega).mul_right (c-z)
  have h2 := double_odd hu hy
  have h3 := (show x ≡ 0 [ZMOD 2] from hx).mul_left w
  have h4 := (show z ≡ 0 [ZMOD 4] from hz).mul_left v
  unfold Int.ModEq at h1 h3 h4
  rw [he,_root_.mul_assoc (2:ℤ) w] at h1
  simp only [mul_zero] at h3 h4
  omega

theorem flip_two {q : V} {x y z a b c : ℤ} (hp : norm 2 q%8 = 7)
    (hx : x%2 = 0) (hy : y%2 = 1) (hz : z%4 = 0)
    (hr : Rotates 2 x y z a b c q) : c%8 = (z+4)%8 := by
  obtain ⟨_,_,_,hc⟩ := hr
  apply change_eight (v:=q.b^2+2*q.c^2) (w:=q.b*q.d-q.a*q.c) hp hx hy hz (pair_two hp)
  unfold C norm at hc
  unfold norm
  linear_combination -hc

theorem flip_three {q : V} {x y z a b c : ℤ} (hp : norm 3 q%24 = 23)
    (hy : y%3 = 0) (hz : z%2 = 0) (hr : Rotates 3 x y z a b c q) :
    c%6 = 0 := by
  obtain ⟨_,_,_,hc⟩ := hr
  let d := q.a^2-q.b^2+3*(q.d^2-q.c^2)
  have hd : d%3 = 0 := by
    have := sq3 q.a
    have := sq3 q.b
    unfold norm at hp
    unfold d
    omega
  have h1 := (show norm 3 q ≡ -1 [ZMOD 6] by unfold Int.ModEq; omega).mul_right c
  have h2 := (show y ≡ 0 [ZMOD 3] from hy).mul_left (q.a*q.b+3*q.c*q.d)
  have h3 := (show d ≡ 0 [ZMOD 3] from hd).mul_right z
  have h4 := (show z ≡ 0 [ZMOD 2] from hz).mul_left d
  unfold Int.ModEq at h1 h2 h3 h4
  simp only [mul_zero,zero_mul] at h2 h3 h4
  rw [← hc] at h1
  unfold C at h1
  rw [_root_.mul_assoc (2:ℤ) (q.a*q.b+3*q.c*q.d)] at h1
  rw [show (2:ℤ)*3 = 6 by decide, _root_.mul_assoc (6:ℤ)] at h1
  have hd6 : (d*z)%6 = 0 := by omega
  have h2' : (2*((q.a*q.b+3*q.c*q.d)*y))%6 = 0 := by omega
  have hh : (-1*c)%6 = 0 := by
    rw [← h1,Int.add_emod,hd6,Int.add_emod (6*_ : ℤ),h2']
    simp
  omega

end Octahedral.Rotation
