import CoverLocal
import OctahedralFinite

set_option autoImplicit false

namespace Octahedral.Cover

/-- The lower and upper margins need not come from the same cubic
polynomial. This also works with a whole interval of allowed shifts. -/
def Corners (y₀ y₁ z₀ z₁ lo hi L U : ℕ) : Prop :=
  z₁ ≤ lo ∧ hi ≤ y₀+z₀ ∧
  (y₀+z₁-lo)^3 + L ≤ y₀^3 ∧ y₁^3 ≤ (y₁+z₀-hi)^3 + U

theorem corners_sound {y₀ y₁ z₀ z₁ lo hi L U y z J : ℕ}
    (ok : Corners y₀ y₁ z₀ z₁ lo hi L U)
    (hy : y₀ ≤ y) (hy' : y < y₁) (hz : z₀ ≤ z) (hz' : z < z₁)
    (hJ : lo ≤ J) (hJ' : J ≤ hi) :
    ∃ c : ℕ, z+1 ≤ J ∧ J+c=y+z ∧ (c+1)^3+L ≤ y^3 ∧ (y+1)^3 ≤ (c+1)^3+U := by
  obtain ⟨ha,hb,hl,hu⟩ := ok
  let c := y+z-J
  have he : J+c=y+z := by unfold c; omega
  refine ⟨c,by omega,he,?_,?_⟩
  · have le := cube_dif (y₀+z₁-lo) y₀ (y-y₀) (by omega)
    rw [Nat.add_sub_of_le hy] at le
    have h := Nat.pow_le_pow_left (show c+1 ≤ y₀+z₁-lo+(y-y₀) by omega) 3
    omega
  · have le := cube_dif (c+1) (y+1) (y₁-(y+1)) (by omega)
    rw [Nat.add_sub_of_le hy'] at le
    have h := Nat.pow_le_pow_left (show y₁+z₀-hi ≤ c+1+(y₁-(y+1)) by omega) 3
    omega

def Band (i j w y z : ℕ) : Prop :=
  ∃ c : ℕ, z+1 ≤ j*w ∧ j*w+c=y+z ∧
    (c+1)^3 + (2*(2+i^3)*w^3 + 536870912) ≤ y^3 ∧
    (y+1)^3 ≤ (c+1)^3 + (2*(2+i^3)+6)*w^3

def Covered (y z : ℕ) : Prop :=
  ∃ i j v w : ℕ, Eligible i j v w ∧ Band i j w y z

/-- The modular tests at three and five are solved for every target.
At two a unit coordinate gives all 16 lifts of the prescribed class. -/
theorem point_of_covered {y z S : ℕ} (h : Covered y z) (hs : S%3 ≠ 0)
    (X E : ℕ) : Point y z S X E := by
  obtain ⟨i,j,v,w,ok,c,hj,hc,hb,ht⟩ := h
  obtain ⟨r,a,b,hr,hr8,hmod⟩ := shift ok hs X E
  obtain ⟨form,mem,hi,h3,h5,hw,_,_,hw',_,hW,hI,_⟩ := ok
  refine ⟨w,j*w,c,1,1,i,1,r,1,1,i,1,1,1,1,hw,hw',hj,hc,
    by decide,le_rfl,le_rfl,hi,by simpa using hW,by simpa using hW,hI,?_,?_,
    hr,hmod,mem,one_dvd _,rfl,rfl,by simp,local_all form h3 h5 hr8,?_,?_⟩
  · rw [add_assoc]; exact hb
  · exact ht
  · intro t ht _
    exact bounded ht (good_prime Nat.prime_three (by decide) (by decide) (by decide) h3 t 7)
  · intro t ht _
    exact bounded ht (good_prime (by decide : Nat.Prime 5)
      (by decide) (by decide) (by decide) h5 t 3)

/-- A separate unconditional large-range theorem. The normalized grid
coordinates suffice, without a regularity or a covering assumption. -/
theorem positive_of_covered {n k A x E y z : ℕ}
    (h : Covered y z) (hk : 1 ≤ k) (hy : y < 122683392)
    (h1 : 2*A^3 < 3*n) (h2 : 3*n ≤ 2*(A+1)^3)
    (hx : octahedral x = n + 268435456*2^k*E)
    (y1 : y*2^k ≤ A) (y2 : A+1 ≤ (y+1)*2^k)
    (z1 : A+1+z*2^k ≤ x) (z2 : x ≤ A+(z+1)*2^k) :
    Positive 7 n := by
  obtain ⟨i,j,v,w,ok,c,hj,hc,hb,ht⟩ := h
  obtain ⟨r,a,b,hr,hr8,hmod⟩ := shift ok (pow_unit k hk).2.1 x E
  obtain ⟨form,_,hi,h3,h5,hw,_,_,_,_,hW,hI,_⟩ := ok
  obtain ⟨u,hu,hua,hxu,cl,ch⟩ := cube_box h1 h2 y1 y2 z1 z2 hj hc
  have hW' : 1*w ≤ 122683392 := by simpa using hW
  obtain ⟨low,high⟩ := size_box (a:=1) y2 hy hu hua cl ch hW' hW' hI
    (by rw [add_assoc]; exact hb) ht
  obtain ⟨m,hm,hnm⟩ := Octahedral.transfer (by positivity) hw hr hx hxu hmod low
  have he : m ≡ r [MOD 8] := by
    have h' := (Nat.mod_modEq m 311040).symm.of_dvd (by decide : 8 ∣ 311040)
    rwa [hm] at h'
  obtain ⟨X,Y,Z,eq⟩ := global form h3 h5 (he.trans hr8)
  exact from_form hu (le_refl 1) (le_refl 1) hi eq hnm high

/-- An explicit collection of sufficient congruence conditions for the
infinite families of bands. -/
def Family (i j v : ℕ) : Prop :=
  (i=2 ∧ j%8=4) ∨
  (i=2 ∧ j%32=0 ∧ v%4=0) ∨
  (i=1 ∧ (j%16=2 ∨ j%16=14) ∧ v%2=0) ∨
  (i=4 ∧ j%16=8 ∧ v%2=0) ∨
  (i=8 ∧ j%16=0 ∧ v%2=0)

set_option maxHeartbeats 4000000 in
theorem family_small {i j v : ℕ} (h : Family i j v) : lowTest i j v := by
  have aux (k d l : ℕ) (hk : k < 9) (hd : d < 32) (hl : l < 4) (hf : Family k d l) :
      lowTest k d l := by
    have rule : ∀ a : Fin 9, ∀ b : Fin 32, ∀ c : Fin 4,
        Family a.val b.val c.val → lowTest a.val b.val c.val := by
      unfold Family lowTest
      decide +kernel
    exact rule ⟨k,hk⟩ ⟨d,hd⟩ ⟨l,hl⟩ hf
  have h' : Family i (j%32) (v%4) := by unfold Family at *; omega
  have test := aux i (j%32) (v%4) (by unfold Family at h; omega) (by omega) (by omega) h'
  intro x e
  obtain ⟨a,b,he⟩ := test x e
  have hv : 24*(v%4) ≡ 24*v [MOD 32] := by
    have h8 := ((Nat.mod_modEq v 4).mul_left' 8).mul_left 3
    rw [show 24*(v%4)=3*(8*(v%4)) by ring, show 24*v=3*(8*v) by ring]
    exact h8
  exact ⟨a,b,((Nat.mod_modEq j 32).symm.mul_right _).trans (he.trans
    (((hv.mul_right e.val).add_right _).add_right _))⟩

theorem eligible_of_family {i j v w : ℕ} (h : Family i j v)
    (scale : v*w = 33554432) (large : 16 ∣ w) (small : i*w ≤ 122683392) :
    Eligible i j v w := by
  have hi : i=1 ∨ i=2 ∨ i=4 ∨ i=8 := by unfold Family at h; omega
  have hw : w ∣ 33554432 := ⟨v, by rw [mul_comm,scale]⟩
  have hp := Nat.pos_of_dvd_of_pos hw (by decide)
  have h3 : w%3 ≠ 0 := fun e =>
    (by decide : ¬3 ∣ 33554432) ((Nat.dvd_of_mod_eq_zero e).trans hw)
  refine ⟨?_,?_,by omega,?_,?_,hp,large,h3,hw.trans (by decide),scale,
    (Nat.le_of_dvd (by decide) hw).trans (by decide),small,family_small h⟩
  all_goals rcases hi with rfl|rfl|rfl|rfl <;> decide +kernel

theorem covered_rectangle {i j v w y₀ y₁ z₀ z₁ y z : ℕ}
    (ok : Eligible i j v w)
    (corners : Corners y₀ y₁ z₀ z₁ (j*w) (j*w)
      (2*(2+i^3)*w^3 + 536870912) ((2*(2+i^3)+6)*w^3))
    (hy : y₀ ≤ y) (hy' : y < y₁) (hz : z₀ ≤ z) (hz' : z < z₁) : Covered y z :=
  ⟨i,j,v,w,ok,corners_sound corners hy hy' hz hz' le_rfl le_rfl⟩

/-- One rectangle alone contains 227050782195712 pairs of grid coordinates.
The theorem permits arbitrary X and E and does not need S even or prime to 5. -/
theorem rectangle {y z S : ℕ}
    (hy : 93177894 ≤ y) (hy' : y < 99207206)
    (hz : 41039834 ≤ z) (hz' : z < 78697660) (hs : S%3 ≠ 0)
    (X E : ℕ) : Point y z S X E := by
  refine point_of_covered ?_ hs X E
  refine covered_rectangle (i:=2) (j:=4) (v:=1) (w:=33554432) ?_ ?_ hy hy' hz hz'
  · exact eligible_of_family (by unfold Family; decide) rfl (by decide) (by decide)
  · unfold Corners
    decide +kernel

end Octahedral.Cover
