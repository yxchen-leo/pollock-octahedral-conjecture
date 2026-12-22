import DirectTensor
import DirectOdd

/-!
Soundness of one removal in the direct traversal of the manuscript.
The inputs to the three local tests may be rounded at different
precisions. Geometry is checked once for the whole rectangle.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Direct

open Grid Transfer

structure Rectangle where
  y₀ : ℕ
  y₁ : ℕ
  z₀ : ℕ
  z₁ : ℕ
  A : ℕ
  J : ℕ
  K : ℕ

structure Contains (B : Rectangle) (y z X : ℕ) : Prop where
  yl : B.y₀ ≤ y
  yh : y < B.y₁
  zl : B.z₀ ≤ z
  zh : z < B.z₁
  limit : y<122683392
  same : 6*X^2+1 ≡ B.A [MOD 2^(B.J+1)]

structure State where
  L : ℕ
  G : ℕ
  H : ℕ

def Prefix (L G H k l g h : ℕ) : Prop :=
  L%3^k=l ∧ G%3^k=g ∧ H%3^k=h

def state (L G H : ℕ) : State := ⟨L%5,G%5,H%5⟩

structure Removal (B : Rectangle) (s : State) (k l g h : ℕ) where
  e : Entry
  W : ℕ
  v : ℕ
  b : ℕ
  n : ℕ
  i : ℕ
  j : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  inv : W*v = radius
  odd : b≤13
  positive : 0<fmin e.f
  coeff : fmax e.f ≤ 240
  corners : Cover.Corners B.y₀ B.y₁ B.z₀ B.z₁ (W*n) (W*n)
    (2*cubes e.f*(W*3^b)^3+536870912) ((2*cubes e.f+6*fmin e.f^3)*(W*3^b)^3)
  two : B.J≤8
  three : B.K≤5
  iJ : i≤B.J
  jK : j≤B.K
  depth : b+j≤k
  even : 2 ∣ n
  bin1 : 2^i ∣ 2*v
  bin2 : 2^i ∣ 4*W
  pass2 : n*B.A ≡ (2*tot e.f+12*x)*3^b [MOD 4*2^i]
  pass3 : Test e.f (3^b) n v l g h (3*3^b*3^j) y
  pass5 : Test e.f (3^b) n v s.L s.G s.H 5 z
  table : ReducedTensor e B.J B.K i j x y z

private theorem centres {f : Triple} {w a y₀ y₁ z₀ z₁ lo hi : ℕ}
    (h : Cover.Corners y₀ y₁ z₀ z₁ lo hi
      (2*cubes f*w^3+536870912) ((2*cubes f+6*a^3)*w^3))
    (lim : y₀ ≤ 122683392) :
    f.1*w ≤ 122683392 ∧ f.2.1*w ≤ 122683392 ∧ f.2.2*w ≤ 122683392 := by
  have e : 2*cubes f*w^3=2*((f.1*w)^3+(f.2.1*w)^3+(f.2.2*w)^3) := by
    unfold cubes; ring
  have b := h.2.2.1
  rw [e] at b
  have small {t : ℕ} (c : t^3≤y₀^3) : t≤122683392 := by
    by_contra! g
    exact (Nat.pow_lt_pow_left (lim.trans_lt g) (by decide : 3 ≠ 0)).not_ge c
  exact ⟨small (by omega),small (by omega),small (by omega)⟩

theorem removal_sound {B : Rectangle} {k l g h L G H X E S y z : ℕ}
    (r : Removal B (state L G H) k l g h)
    (hy : Contains B y z X) (even : S%2=0)
    (c : Coordinates S X E L G H) (pref : Prefix L G H k l g h) :
    PaperPoint y z S X E := by
  have hi := r.iJ.trans r.two
  have hj := r.jK.trans r.three
  have div : 4*2^r.i ∣ 2*2^(B.J+1) := by
    rw [pow_succ,show 2*(2^B.J*2)=4*2^B.J by ring]
    exact Nat.mul_dvd_mul_left 4 (Nat.pow_dvd_pow 2 r.iJ)
  have test2 := two_pass (f:=r.e.f) (E:=E) even r.even r.bin1 r.bin2
    (((hy.same.mul_left' r.n).of_dvd (dvd_trans div
      (Nat.mul_dvd_mul_right r.even _))).trans r.pass2)
  obtain ⟨rL,rG,rH⟩ := pref
  have dp : 3*3^r.b*3^r.j ∣ 3*3^k := by
    rw [mul_assoc,← pow_add]
    exact Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 3 r.depth)
  have dm : 3*3^r.b*3^r.j ∣ modulus := by
    rw [mul_assoc,← pow_add,mul_comm,← pow_succ]
    exact dvd_trans (Nat.pow_dvd_pow 3 (by have := r.odd; omega : r.b+r.j+1≤19))
      (dvd_mul_right _ 5)
  have t3 := extend_test r.pass3 dp (rL ▸ Nat.mod_modEq L (3^k))
    (rG ▸ Nat.mod_modEq G (3^k)) (rH ▸ Nat.mod_modEq H (3^k))
  have t5 := extend_test r.pass5 (by decide : 5 ∣ 3*5) (Nat.mod_modEq L 5)
    (Nat.mod_modEq G 5) (Nat.mod_modEq H 5)
  have m5 : 5 ∣ modulus := by decide
  have test3 := odd_pass c r.inv dm t3
  have test5 := odd_pass c r.inv m5 t5
  obtain ⟨M,hM,eq,u,v,w⟩ := join_residues hi hj test2 test3 test5
  have localTest := common_choice r.two r.three r.iJ r.jK r.table c.cp3 c.cp5
    (c.inv.of_dvd (by decide)) (c.inv.of_dvd m5) u v w
  have hd : r.W*3^r.b ∣ 53496602689536 :=
    Nat.mul_dvd_mul (show r.W ∣ radius from ⟨r.v,r.inv.symm⟩) (Nat.pow_dvd_pow 3 r.odd)
  have bound := centres r.corners (hy.yl.trans hy.limit.le)
  exact ⟨r.e,r.W*3^r.b,r.W*r.n,M,Nat.pos_of_dvd_of_pos hd (by decide),hd,r.coeff,
    region_of_corners r.positive (Grid.min_le _) bound r.corners
      hy.yl hy.yh hy.zl hy.zh le_rfl le_rfl,hM,restore_scale (f:=r.e.f) r.inv eq,localTest⟩

end Octahedral.Direct
