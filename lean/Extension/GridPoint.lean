import GridCRT

/-!
The bridge from a single geometric and modular certificate to the exact
existential conclusion of the covering lemma. Here n is the paper's j,
T is the product W s and q is the odd part of the scale.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


def tot (f : Triple) := f.1 + f.2.1 + f.2.2
def cubes (f : Triple) := f.1^3 + f.2.1^3 + f.2.2^3
def lhs (n T X : ℕ) := n*(6*X^2+1)+2*n^3*T^2
def rhs (f : Triple) (q n v T X E : ℕ) :=
  24*v*E+6*X*n^2*T+4*cubes f*q^3*T^2+2*tot f*q

def Pass (f : Triple) (q n v T X E m u : ℕ) : Prop :=
  lhs n T X ≡ rhs f q n v T X E + 12*q*u [MOD m]

def Region (f : Triple) (a w J y z : ℕ) : Prop :=
  0 < a ∧ a ≤ f.1 ∧ a ≤ f.2.1 ∧ a ≤ f.2.2 ∧
  f.1*w ≤ 122683392 ∧ f.2.1*w ≤ 122683392 ∧ f.2.2*w ≤ 122683392 ∧
  ∃ c : ℕ, z+1 ≤ J ∧ J+c=y+z ∧
    (c+1)^3+2*cubes f*w^3+536870912 ≤ y^3 ∧
    (y+1)^3 ≤ (c+1)^3+(2*cubes f+6*a^3)*w^3

theorem region_of_corners {f : Triple} {a w J y z y₀ y₁ z₀ z₁ lo hi : ℕ}
    (ha : 0 < a) (h : a ≤ f.1 ∧ a ≤ f.2.1 ∧ a ≤ f.2.2)
    (hw : f.1*w ≤ 122683392 ∧ f.2.1*w ≤ 122683392 ∧ f.2.2*w ≤ 122683392)
    (hc : Cover.Corners y₀ y₁ z₀ z₁ lo hi
      (2*cubes f*w^3+536870912) ((2*cubes f+6*a^3)*w^3))
    (hy : y₀ ≤ y) (hy' : y < y₁) (hz : z₀ ≤ z) (hz' : z < z₁)
    (hl : lo ≤ J) (hu : J ≤ hi) : Region f a w J y z := by
  obtain ⟨c,hj,he,hb,ht⟩ := Cover.corners_sound hc hy hy' hz hz' hl hu
  exact ⟨ha,h.1,h.2.1,h.2.2,hw.1,hw.2.1,hw.2.2,c,hj,he,by rw [add_assoc]; exact hb,ht⟩

theorem restore_scale {f : Triple} {W q n v S X E r : ℕ} (hv : W*v=33554432)
    (h : Pass f q n v (W*S) X E (12*q*311040) r) :
    W*n*(6*X^2+1)+2*(W*n)^3*S^2 ≡
      805306368*E+6*X*(W*n)^2*S+4*cubes f*(W*q)^3*S^2+
      2*tot f*(W*q)+12*(W*q)*r [MOD 12*(W*q)*311040] := by
  unfold Pass lhs rhs at h
  rw [show 805306368=24*(W*v) by rw [hv]]
  convert h.mul_left' W using 1 <;> ring

theorem point_of_tests {e : Entry} {W v b n a y z S X E i j u r t : ℕ}
    (hv : W*v=33554432) (hb : b ≤ 13)
    (hreg : Region e.f a (W*3^b) (W*n) y z)
    (hs : Certified e) (hi : i ≤ 8) (hj : j ≤ 5) (accept : Accepts e i j u r t)
    (h2 : Pass e.f (3^b) n v (W*S) X E (4*2^i) u)
    (h3 : Pass e.f (3^b) n v (W*S) X E (3*3^b*3^j) r)
    (h5 : Pass e.f (3^b) n v (W*S) X E 5 t) : Cover.Point y z S X E := by
  obtain ⟨ha,hf,hg,hi',hf',hg',hi'',c,hj',hc,hl,ht⟩ := hreg
  obtain ⟨m,hm,eq,d2,d3,d5⟩ := join_residues hi hj h2 h3 h5
  obtain ⟨s,⟨hs0,hs1,hp,hq,hl'⟩,t2,t3,t5⟩ := hs i j u r t m hi hj accept d2 d3 d5
  have hd : W*3^b ∣ 53496602689536 :=
    Nat.mul_dvd_mul (show W ∣ 33554432 from ⟨v,hv.symm⟩) (Nat.pow_dvd_pow 3 hb)
  exact ⟨W*3^b,W*n,c,e.f.1,e.f.2.1,e.f.2.2,a,m,
    s.g.1,s.g.2.1,s.g.2.2,s.h,s.roots.1,s.roots.2.1,s.roots.2.2,
    Nat.pos_of_dvd_of_pos hd (by decide),hd,hj',hc,ha,hf,hg,hi',hf',hg',hi'',hl,ht,
    hm,restore_scale (f:=e.f) hv eq,hs0,hs1,hp,hq,hl',t2,t3,t5⟩

end Octahedral.Grid
