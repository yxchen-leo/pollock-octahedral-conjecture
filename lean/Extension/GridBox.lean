import GridDecode

/-!
Coordinates, shifts and coefficient bounds for all words that pass
admissibility. The shifted endpoints share the same value of y+z.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


structure Inside (t y z : ℕ) : Prop where
  yl : baseY t ≤ y
  yh : y < baseY t + side t
  zl : baseZ t ≤ z
  zh : z < baseZ t + side t

def lowLimit (wd : ℕ) :=
  2*dSum wd*scale wd*scale wd*scale wd+536870912
def highLimit (wd : ℕ) :=
  let a := item wd &&& 255
  (2*dSum wd + 6*a*a*a)*scale wd*scale wd*scale wd

theorem pick_lt (x i d : ℕ) : pick x i (spanBits d) < 2^d := by
  rw [pick_eq]
  exact Nat.mod_lt _ (by positivity)

theorem fetch_lt (x d i : ℕ) : fetch x d i < 2^d := pick_lt _ _ d

theorem coords (t : ℕ) :
    baseY t < 2^27 ∧ baseZ t < 2^28 ∧ side t ≤ 2^20 ∧
    baseY t + side t ≤ 2^29 ∧ baseZ t + side t ≤ 2^29 ∧ cornerA t ≤ 2^29 := by
  have hy : baseY t < 2^27 := by
    change t &&& 2^27-1 < 2^27
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hz : baseZ t < 2^28 := pick_lt t 27 28
  have hs : side t ≤ 2^20 := by
    unfold side
    rw [one_shift]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ
      (Nat.mod_lt (pick t 55 31) (by decide : 0<21)))
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ baseY t+baseZ t+side t ≤ 2^29
  exact ⟨hy,hz,hs,by omega,by omega,by omega⟩

theorem min_le (f : Triple) : fmin f ≤ f.1 ∧ fmin f ≤ f.2.1 ∧ fmin f ≤ f.2.2 := by
  unfold fmin
  omega

theorem scaled_le {wd : ℕ} (a : Admitted wd) :
    (chosen wd).f.1 * scale wd ≤ 122683392 ∧
    (chosen wd).f.2.1 * scale wd ≤ 122683392 ∧
    (chosen wd).f.2.2 * scale wd ≤ 122683392 := by
  have mx (b : ℕ) (h : b ≤ fmax (chosen wd).f) : b * scale wd ≤ 122683392 :=
    (Nat.mul_le_mul_right _ h).trans a.size
  exact ⟨mx _ (by unfold fmax; omega),mx _ (by unfold fmax; omega),mx _ (by unfold fmax; omega)⟩

theorem limits_eq {wd : ℕ} (a : Admitted wd) :
    lowLimit wd = 2*cubes (chosen wd).f * scale wd^3+536870912 ∧
    highLimit wd = (2*cubes (chosen wd).f + 6*fmin (chosen wd).f^3)*scale wd^3 := by
  simp only [lowLimit,highLimit,a.d,a.lo]
  constructor <;> ring

private theorem cube_le {x : ℕ} (h : x ≤ 122683392) : x^3 ≤ 2^81 :=
  (Nat.pow_le_pow_left h 3).trans (by decide)

theorem limits_bound {wd : ℕ} (a : Admitted wd) :
    shift wd ≤ 2^29 ∧ lowLimit wd ≤ 2^88 ∧ highLimit wd ≤ 2^88 := by
  obtain ⟨hl,hu⟩ := limits_eq a
  rw [hl,hu]
  obtain ⟨b,c,d⟩ := scaled_le a
  let f := (chosen wd).f
  let w := scale wd
  have b1 := cube_le b
  have c1 := cube_le c
  have d1 := cube_le d
  have l := cube_le ((Nat.mul_le_mul_right w (min_le f).1).trans b)
  have h : cubes f * w^3 = (f.1*w)^3+(f.2.1*w)^3+(f.2.2*w)^3 := by
    unfold cubes; ring
  have e : fmin f ^3 * w^3 = (fmin f * w)^3 := (mul_pow ..).symm
  change shift wd ≤ 2^29 ∧ 2*cubes f*w^3+536870912 ≤ 2^88 ∧
    (2*cubes f+6*fmin f^3)*w^3 ≤ 2^88
  rw [add_mul, mul_assoc 2 (cubes f), mul_assoc 6, h, e]
  dsimp only [f,w] at *
  exact ⟨a.shift_le.trans (by decide),by omega,by omega⟩

end Octahedral.Grid
