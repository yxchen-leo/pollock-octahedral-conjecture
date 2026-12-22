import PaperRound

/-!
The real-variable version of the corner argument. The large-range
Lean proof also has a fully integral version in OctahedralLarge.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Paper

noncomputable def F (Y V D α : ℝ) := Y^3-(Y-V)^3-2*D*α^3

theorem F_mono {y Y v V : ℝ} (D α : ℝ) (hv : 0≤v)
    (hy : v≤y) (hY : y≤Y) (hle : v≤V) (hV : V≤Y) :
    F y v D α ≤ F Y V D α := by
  have h : (Y-V)^3 ≤ (Y-v)^3 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hV) (sub_le_sub_left hle Y) _
  have d : 0 ≤ v*(Y-y)*(Y+y-v) :=
    mul_nonneg (mul_nonneg hv (sub_nonneg.mpr hY)) (by linarith)
  unfold F
  linarith only [h,d]

theorem corner_delta {Y V y z J c R w D a : ℝ} (hR : 0<R)
    (hl : y ≤ R*Y) (hh : R*Y ≤ y+1)
    (vl : J-z-1 ≤ R*V) (vh : R*V ≤ J-z)
    (jl : z+1≤J) (jh : J-z≤y) (ce : J+c=y+z)
    (cl : (c+1)^3+2*D*w^3+R^3/2^46 ≤ y^3)
    (ch : (y+1)^3 ≤ (c+1)^3+(2*D+6*a^3)*w^3) :
    1/2^46 ≤ F Y V D (w/R) ∧ F Y V D (w/R) ≤ 6*a^3*(w/R)^3 := by
  have t : (J-z-1)/R ≤ V := (div_le_iff₀ hR).mpr (by linarith)
  have u : 0 ≤ (J-z-1)/R := div_nonneg (by linarith) hR.le
  have l : V ≤ (J-z)/R := (le_div_iff₀ hR).mpr (by linarith)
  have m : (J-z)/R ≤ y/R := div_le_div_of_nonneg_right jh hR.le
  have p : y/R ≤ Y := (div_le_iff₀ hR).mpr (by linarith)
  have q : Y ≤ (y+1)/R := (le_div_iff₀ hR).mpr (by linarith)
  constructor
  · refine le_trans ?_ (F_mono D (w/R) u (t.trans (l.trans m)) p t (l.trans (m.trans p)))
    unfold F
    rw [← sub_div,show y-(J-z-1)=c+1 by linarith]
    field_simp
    linarith only [cl]
  · refine le_trans (F_mono D (w/R) (u.trans t) (l.trans (m.trans p)) q l
      (m.trans (p.trans q))) ?_
    unfold F
    rw [← sub_div,show y+1-(J-z)=c+1 by linarith]
    field_simp
    linarith only [ch]

noncomputable def Pr (x : ℝ) := (2*x^3+x)/3

theorem normalized_real {S Y n : ℝ} (V α f g i : ℝ) (hS : 0<S)
    (hY : Y^3=3*n/(2*S^3)) :
    let t := S*α
    let u := S*(Y-V)
    let N := n-Pr u-2*(Pr (f*t)+Pr (g*t)+Pr (i*t))
    3*N/(2*S^3)=F Y V (f^3+g^3+i^3) α - (Y-V+2*(f+g+i)*α)/(2*S^2) := by
  dsimp [Pr,F]
  rw [hY]
  field_simp
  ring

theorem margin_real {S Y V U α a D N : ℝ} (hS : 2^26 ≤ S) (hy : Y<4)
    (hv : 0≤V) (hv' : V<Y) (hp : 0≤U*α) (hf : U*α<12)
    (hl : 1/2^46 ≤ F Y V D α) (hu : F Y V D α ≤ 6*a^3*α^3)
    (he : 3*N/(2*S^3)=F Y V D α-(Y-V+2*U*α)/(2*S^2)) :
    0<N ∧ N<4*a^3*(S*α)^3 := by
  have pos : 0<S := by linarith
  have sm : 0 < (Y-V+2*U*α)/(2*S^2) := div_pos (by linarith) (by positivity)
  have bg : (Y-V+2*U*α)/(2*S^2) < 1/2^46 := by
    rw [div_lt_iff₀ (by positivity)]
    have b : ((2:ℝ)^26)^2 ≤ S^2 := pow_le_pow_left₀ (by norm_num) hS _
    linarith only [b,hf,hy,hv]
  constructor
  · have h : 0 < 3*N/(2*S^3) := by linarith only [he,hl,bg]
    rw [lt_div_iff₀ (by positivity)] at h
    linarith only [h]
  · have h : 3*N/(2*S^3) < 6*a^3*α^3 := by linarith only [he,hu,sm]
    rw [div_lt_iff₀ (by positivity)] at h
    linarith only [h]

end Octahedral.Paper
