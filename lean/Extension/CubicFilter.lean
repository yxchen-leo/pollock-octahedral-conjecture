import CoverLocal
import Mathlib.Data.List.Dedup

set_option autoImplicit false

namespace Octahedral.Cover

/-- Enumerate the image, keeping each derivative residue only once. -/
def derivatives (m : ℕ) : List ℕ :=
  ((List.range m).map (fun x => (6*x^2+1)%m)).dedup

theorem derivative_mem {m : ℕ} (hm : 0 < m) (n : ℕ) :
    n ∈ derivatives m ↔ ∃ x : ℕ, n = (6*x^2+1)%m := by
  simp only [derivatives,List.mem_dedup,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨x,_,e⟩; exact ⟨x,e.symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x%m,Nat.mod_lt _ hm,(((Nat.mod_modEq x m).pow 2).mul_left 6).add_right 1⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem derivative_counts :
    (derivatives 128).Nodup ∧ (derivatives 128).length = 12 ∧
    (derivatives 512).Nodup ∧ (derivatives 512).length = 44 := by
  refine ⟨List.nodup_dedup _, ?_, List.nodup_dedup _, ?_⟩ <;> decide +kernel

/-- The cubic filter of Section 6, evaluated on integer representatives. -/
def phi (L G H x : ℤ) := 3*L + (1+3*G+6*H^2)*x - 6*H*x^2 + 2*x^3

theorem initial (L G H x : ℤ) : 3 ∣ phi L G H x := by
  have h : 3 ∣ x+2*x^3 := by
    obtain ⟨u,hu⟩ := Int.modEq_iff_add_fac.mp (Int.mod_modEq x 3)
    have key (r t : ℤ) (hr : 0 ≤ r) (hr' : r < 3) : 3 ∣ (r+3*t)+2*(r+3*t)^3 := by
      rw [show (r+3*t)+2*(r+3*t)^3 =
        r+2*r^3+3*(t+6*r^2*t+18*r*t^2+18*t^3) by ring]
      exact dvd_add (by interval_cases r <;> decide) (dvd_mul_right _ _)
    exact hu.symm ▸ key (x%3) u (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
  rw [show phi L G H x = (x+2*x^3) + 3*(L+(G+2*H^2)*x-2*H*x^2) by unfold phi; ring]
  exact dvd_add h (dvd_mul_right _ _)

/-- The first-order expansion has unit coefficient even at the first
lifting step. The quadratic and cubic errors vanish at the next level. -/
theorem change {x y : ℤ} (L G H : ℤ) (k : ℕ)
    (same : x ≡ y [ZMOD 3^(k+1)]) :
    phi L G H x + (y-x) ≡ phi L G H y [ZMOD 3^(k+2)] := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_add_fac.mp same
  obtain ⟨t,ht⟩ : (3 : ℤ) ∣ y-x :=
    dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero k)) (Int.modEq_iff_dvd.mp same)
  apply Int.modEq_iff_dvd.mpr
  refine ⟨u*(G+2*H^2-4*H*x-2*H*(y-x)+2*x^2+2*x*(y-x)+2*t*(y-x)),?_⟩
  rw [show 3^(k+2) = (3:ℤ)^(k+1)*3 by ring]
  have du : 3^(k+1)*u = y-x := by rw [hu]; ring
  rw [show (3:ℤ)^(k+1)*3*(u*(G+2*H^2-4*H*x-2*H*(y-x)+2*x^2+2*x*(y-x)+2*t*(y-x))) =
      (3^(k+1)*u)*(3*(G+2*H^2-4*H*x-2*H*(y-x)+2*x^2+2*x*(y-x))+2*(3*t)*(y-x)) by ring,
      du,← ht]
  unfold phi
  ring

theorem unique_digit {L G H x : ℤ} (k : ℕ) (root : 3^(k+1) ∣ phi L G H x) :
    let y := x-phi L G H x
    x ≡ y [ZMOD 3^(k+1)] ∧ 3^(k+2) ∣ phi L G H y ∧
      ∀ z : ℤ, x ≡ z [ZMOD 3^(k+1)] → 3^(k+2) ∣ phi L G H z →
        z ≡ y [ZMOD 3^(k+2)] := by
  intro y
  have hxy : x ≡ y [ZMOD 3^(k+1)] := by
    rw [Int.modEq_iff_dvd, show y-x = -phi L G H x by unfold y; ring]
    exact dvd_neg.mpr root
  have hy := change L G H k hxy
  rw [show phi L G H x+(y-x)=0 by unfold y; ring] at hy
  refine ⟨hxy,Int.modEq_zero_iff_dvd.mp hy.symm,?_⟩
  intro z hz he
  have hz' := (change L G H k hz).trans (Int.modEq_zero_iff_dvd.mpr he)
  rw [show phi L G H x+(z-x)=z-y by unfold y; ring] at hz'
  have key := hz'.add_right y
  simpa only [sub_add_cancel,zero_add] using key

end Octahedral.Cover
