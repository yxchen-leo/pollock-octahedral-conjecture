import GridBox

/-!
The manuscript's cover, retaining both the coefficient ceiling and
the exact minimum. The application in OctahedralLarge needs only the
weaker conclusion Point. Each substitution has positive multipliers.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


def PaperPoint (y z S X E : ℕ) : Prop :=
  ∃ (e : Entry) (w J r : ℕ),
    0<w ∧ w ∣ 53496602689536 ∧ fmax e.f ≤ 240 ∧
    Region e.f (fmin e.f) w J y z ∧ r<311040 ∧
    J*(6*X^2+1)+2*J^3*S^2 ≡
      805306368*E+6*X*J^2*S+4*cubes e.f*w^3*S^2+
      2*tot e.f*w+12*w*r [MOD 12*w*311040] ∧ Local e r

theorem paper_point_implies_point {y z S X E : ℕ} (h : PaperPoint y z S X E) :
    Cover.Point y z S X E := by
  obtain ⟨e,w,J,r,hw,hd,_,reg,hr,eq,s,⟨hs0,hs1,hp,hq,hl⟩,t2,t3,t5⟩ := h
  obtain ⟨ha,hf,hg,hi,hf',hg',hi',c,hj,hc,lo,up⟩ := reg
  exact ⟨w,J,c,e.f.1,e.f.2.1,e.f.2.2,fmin e.f,r,
    s.g.1,s.g.2.1,s.g.2.2,s.h,s.roots.1,s.roots.2.1,s.roots.2.2,
    hw,hd,hj,hc,ha,hf,hg,hi,hf',hg',hi',lo,up,hr,eq,hs0,hs1,hp,hq,hl,t2,t3,t5⟩

theorem positive_substitution {e : Entry} {s : Substitution} (h : Matches e s) :
    0<s.h ∧ 0<s.roots.1 ∧ 0<s.roots.2.1 ∧ 0<s.roots.2.2 := by
  obtain ⟨m,d,x,y,z⟩ := h
  have hp := Nat.pos_of_dvd_of_pos d (by decide : 0<62208)
  have hq := Nat.pos_of_dvd_of_pos (listed_factors _ _ _ m) (by decide)
  have bound {a v g : ℕ} (u : a*v^2=s.h*g) (b : 0<g) : 0<v := by
    have p := Nat.mul_pos hp b
    rw [← u] at p
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0] at p
    simp at p
  have g1 := Nat.pos_of_mul_pos_left hq
  have g2 := Nat.pos_of_mul_pos_right hq
  exact ⟨hp,bound x (Nat.pos_of_mul_pos_right g2),bound y (Nat.pos_of_mul_pos_left g2),bound z g1⟩

private theorem limits_checked : (List.range 2048).all
    (fun i => Nat.ble (fmax (table.get i).f) 240) = true := by
  decide +kernel

theorem chosen_limit (wd : ℕ) : fmax (chosen wd).f ≤ 240 := by
  have h : wd &&& 2047 < 2048 :=
    (Nat.and_le_right (n:=wd) (m:=2047)).trans_lt (by decide)
  have b := List.all_eq_true.mp limits_checked _ (List.mem_range.mpr h)
  simpa only [chosen,Nat.ble_eq] using b

end Octahedral.Grid
