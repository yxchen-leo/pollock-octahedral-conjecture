import DirectOdd
import CubicFilter

/-!
The shift filter in Section 6. Work with the integer numerator 12 v² T.
No division by 3 in a residue ring is needed. For b > 0 the
integrality test at 3 is equivalent to the indicated root condition.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Direct

open Grid Transfer

def num (U D q j v L G H : ℤ) : ℤ :=
  3*L*v^3 + (1+3*G+6*H^2)*j*v^2 + 2*j^3 -
    ((1+3*G)*(2*U*q)*v^2 + 6*H*j^2*v + 4*D*q^3)

theorem test_iff {f : Triple} {q j v L G H m u : ℕ} :
    Test f q j v L G H m u ↔
      num (tot f) (cubes f) q j v L G H ≡ 12*(v:ℤ)^2*q*u [ZMOD (m:ℤ)] := by
  unfold Test left right num
  rw [← Int.natCast_modEq_iff,Int.modEq_iff_dvd,Int.modEq_iff_dvd]
  push_cast
  refine Iff.of_eq (congrArg (fun z : ℤ => (m:ℤ) ∣ z) ?_)
  ring

theorem shifted {U D q j v L G H ρ : ℤ} (hq : 3 ∣ q)
    (hj : j ≡ v*ρ+2*U*q [ZMOD 3*q]) :
    num U D q j v L G H ≡ v^3 * Cover.phi L G H ρ [ZMOD 3*q] := by
  have ch : num U D q j v L G H ≡ num U D q (v*ρ+2*U*q) v L G H [ZMOD 3*q] :=
    ((((hj.mul_left _).mul_right _).add_left _).add ((hj.pow 3).mul_left _)).sub
      ((((hj.pow 2).mul_left _).mul_right _).add_left _ |>.add_right _)
  apply ch.trans
  obtain ⟨c,rfl⟩ := hq
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(4*U*v^2*H^2-8*H*v^2*ρ*U-8*H*v*U^2*(3*c)+
    4*v^2*ρ^2*U+8*v*ρ*U^2*(3*c)+(16*U^3-4*D)*(3*c)*c),?_⟩
  unfold num Cover.phi
  ring

theorem filter_iff {U D q j v L G H : ℤ} (hq : 3 ∣ q) (hv : IsCoprime (3*q) v) :
    3*q ∣ num U D q j v L G H ↔
      ∃ ρ : ℤ, j ≡ v*ρ+2*U*q [ZMOD 3*q] ∧ 3*q ∣ Cover.phi L G H ρ := by
  constructor
  · intro h
    obtain ⟨a,b,t⟩ := hv
    let ρ := b*(j-2*U*q)
    have hj : j ≡ v*ρ+2*U*q [ZMOD 3*q] := by
      refine Int.modEq_iff_dvd.mpr ⟨-a*(j-2*U*q),?_⟩
      unfold ρ
      linear_combination (j-2*U*q)*t
    have hp : IsCoprime (3*q) (v^3) := (show IsCoprime (3*q) v from ⟨a,b,t⟩).pow_right
    exact ⟨ρ,hj,hp.dvd_of_dvd_mul_left ((shifted hq hj).dvd_iff.mp h)⟩
  · rintro ⟨ρ,hj,hr⟩
    exact (shifted hq hj).dvd_iff.mpr (dvd_mul_of_dvd_right hr _)

theorem shift_filter (b d : ℕ) (U D j L G H : ℤ) (hb : 0 < b) :
    3^(b+1) ∣ num U D (3^b) j (2^d) L G H ↔
      ∃ ρ : ℤ, j ≡ 2^d*ρ+2*U*3^b [ZMOD 3^(b+1)] ∧ 3^(b+1) ∣ Cover.phi L G H ρ := by
  have hc : IsCoprime (3:ℤ) 2 := ⟨1,-1,by decide⟩
  have ha : IsCoprime ((3:ℤ)*3^b) (2^d) := by rw [← pow_succ']; exact hc.pow
  rw [pow_succ']
  exact filter_iff (dvd_pow_self 3 hb.ne') ha

end Octahedral.Direct
