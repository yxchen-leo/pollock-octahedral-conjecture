import BinaryDescent
import SplitRows

/-!
The exceptional class 5 mod 12 of x² + 4y² + 36z².
See Jones and Pall, Acta Math. 70 (1939), p. 173.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Split
open Transfer Binary

theorem repair436 {n : ℕ} (hn : n%12 = 5) (x y z : ℤ) (hz : z%3 ≠ 0)
    (e : (n:ℤ) = x^2 + 2*y^2 + 2*z^2) :
    Represented (1,4,36) n := by
  have hpos : 0 < x^2 + 2*y^2 := by
    have := sq_nonneg x
    have := sq_nonneg y
    omega
  obtain ⟨a,b,h,ha⟩ := primitive3 x y hpos
  rw [h] at e
  have hb : b%3 ≠ 0 := by
    have := sq3 z
    have := sq3 b
    have := sq3 a
    omega
  have hpar : b%2 = z%2 := by
    have := sq4 a
    have := sq4 b
    have := sq4 z
    omega
  obtain ⟨v,hv,h6⟩ : ∃ v : ℤ, v^2 = z^2 ∧ (b-v)%6 = 0 := by
    by_cases h' : (b-z)%6 = 0
    · exact ⟨z,rfl,h'⟩
    · refine ⟨-z,by ring,?_⟩
      have h1 : b%3 = 1 ∨ b%3 = 2 := by omega
      have h2 : z%3 = 1 ∨ z%3 = 2 := by omega
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> omega
  obtain ⟨w,hw⟩ := Int.dvd_iff_emod_eq_zero.mpr h6
  refine signed a (v+3*w) w ?_
  norm_num
  rw [e,← hv]
  rw [show b = 6*w+v by omega]
  ring

theorem row_1_4_36 : Regular (1,4,36) := by
  intro n h
  by_cases hn : n%12 = 5
  · have loc : Local (1,2,2) n :=
      embedding (f := (1,4,36)) ((1,0,0),(0,1,3),(0,1,-3)) (by decide +kernel) h
    obtain ⟨x,y,z,e⟩ := toSigned (a:=1) (b:=2) (c:=2) (reg_1_2_2 n loc)
    norm_num at e
    by_cases hz : z%3 ≠ 0
    · exact repair436 hn x y z hz e
    · apply repair436 hn x z y
      · have := sq3 x
        have := sq3 y
        have := sq3 z
        omega
      · rw [e]; ring
  · exact other_1_4_36 h hn

end Octahedral.Split
