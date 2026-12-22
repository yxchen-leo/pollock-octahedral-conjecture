import CoverBands

set_option autoImplicit false

namespace Octahedral.Cover

/-- 12 B times the odd part of C. -/
def period : ℕ := 5950778711040

private theorem cancel_aux {w t a b : ℕ} (ht : w ∣ t * 2^25)
    (h : t*a ≡ t*b [MOD w]) (hp : a%2 ≠ b%2) (le : a ≤ b) : w ∣ t := by
  have hd := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left t le)).mp h
  rw [← Nat.mul_sub] at hd
  have odd : Odd (b-a) := ⟨(b-a)/2,by omega⟩
  have hg : Nat.gcd (b-a) (2^25) = 1 := (Nat.coprime_two_right.mpr odd).pow_right 25
  have dvd := Nat.dvd_gcd hd ht
  rwa [Nat.gcd_mul_left, hg, mul_one] at dvd

/-- The even part of every possible scale divides the shift. This follows
from the congruence itself, including for witnesses outside our family. -/
theorem shift_factor {w J f g i r S X E : ℕ} (hw : w ∣ 53496602689536)
    (hm : J*(6*X^2+1)+2*J^3*S^2 ≡
      805306368*E+6*X*J^2*S+4*(f^3+g^3+i^3)*w^3*S^2+
      2*(f+g+i)*w+12*w*r [MOD 12*w*311040]) :
    w ∣ J*1594323 := by
  let a := 6*X^2+1+2*J^2*S^2
  let b := 6*X*J*S
  let t := J*1594323
  have ht : w ∣ t*2^25 := by
    unfold t
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hw J
  have hd : w ∣ 805306368*1594323 := hw.trans (by decide)
  have l := (hm.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left w 12) 311040)).mul_right 1594323
  have u : w ∣ 805306368*1594323*E + w*
      ((4*(f^3+g^3+i^3)*w^2*S^2+2*(f+g+i)+12*r)*1594323) :=
    dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_right _ _)
  have h : t*a ≡ t*b [MOD w] := by
    have eq := (Nat.modEq_zero_iff_dvd.mpr u).add_left (t*b)
    rw [add_zero] at eq
    refine Nat.ModEq.trans ?_ eq
    unfold t a b
    convert l using 1 <;> ring
  have hp : a%2 ≠ b%2 := by
    unfold a b
    simp [Nat.add_mod,Nat.mul_mod]
  rcases le_total a b with ha|ha
  · exact cancel_aux ht h hp ha
  · exact cancel_aux ht h.symm (Ne.symm hp) ha

private theorem mul_period {w t a b : ℕ} (h : a ≡ b [MOD period])
    (ht : w ∣ t*1594323) : t*a ≡ t*b [MOD 12*w*311040] := by
  apply (h.mul_left' t).of_dvd
  rw [show t * period = 12*(t*1594323)*311040 by unfold period; ring]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ ht) _

theorem congruence_period {w J f g i r S X E S' X' E' : ℕ}
    (hw : w ∣ 53496602689536)
    (hm : J*(6*X^2+1)+2*J^3*S^2 ≡
      805306368*E+6*X*J^2*S+4*(f^3+g^3+i^3)*w^3*S^2+
      2*(f+g+i)*w+12*w*r [MOD 12*w*311040])
    (hs : S ≡ S' [MOD period]) (hx : X ≡ X' [MOD period])
    (he : E ≡ E' [MOD period]) :
    J*(6*X'^2+1)+2*J^3*S'^2 ≡
      805306368*E'+6*X'*J^2*S'+4*(f^3+g^3+i^3)*w^3*S'^2+
      2*(f+g+i)*w+12*w*r [MOD 12*w*311040] := by
  have hd := shift_factor hw hm
  have hJ (a : ℕ) : w ∣ J*a*1594323 := by
    rw [mul_right_comm]; exact dvd_mul_of_dvd_left hd _
  have h1 := mul_period (((hx.pow 2).mul_left 6).add_right 1) hd
  have h2 := mul_period (hs.pow 2) (show w ∣ 2*J^3*1594323 by
    rw [show 2*J^3=J*(2*J^2) by ring]; apply hJ)
  have h3 := mul_period he (hw.trans (by decide : 53496602689536 ∣ 805306368*1594323))
  have h4 := mul_period (hx.mul hs) (show w ∣ 6*J^2*1594323 by
    rw [show 6*J^2=J*(6*J) by ring]; apply hJ)
  rw [show 6*J^2*(X*S)=6*X*J^2*S by ring, show 6*J^2*(X'*S')=6*X'*J^2*S' by ring] at h4
  have h5 := mul_period (hs.pow 2)
    (show w ∣ 4*(f^3+g^3+i^3)*w^3*1594323 from
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self w (by decide : 3≠0)) _) _)
  exact (h1.add h2).symm.trans (hm.trans ((((h3.add h4).add h5).add_right _).add_right _))

theorem point_period {y z S X E S' X' E' : ℕ}
    (h : Point y z S X E)
    (hs : S ≡ S' [MOD period]) (hx : X ≡ X' [MOD period])
    (he : E ≡ E' [MOD period]) : Point y z S' X' E' := by
  obtain ⟨w,J,c,f,g,i,a,r,A,B,C,h,p,q,l,hw,d,hj,hc,ha,hf,hg,hi,
    hf',hg',hi',hb,ht,hr,hm,rest⟩ := h
  exact ⟨w,J,c,f,g,i,a,r,A,B,C,h,p,q,l,hw,d,hj,hc,ha,hf,hg,hi,
    hf',hg',hi',hb,ht,hr,congruence_period d hm hs hx he,rest⟩

/-- The remaining finite obligation. Each modular parameter has been
shortened by 2^25. Points covered by the verified bands can be omitted. -/
def Remaining : Prop :=
  ∀ y z S X E : ℕ, 60817408 ≤ y → y < 122683392 → z < 268435456 →
    S < period → X < period → E < period →
    S%2=0 → S%3 ≠ 0 → S%5 ≠ 0 → ¬Covered y z → Point y z S X E

theorem h3_iff : H3 ↔ Remaining := by
  constructor
  · intro h y z S X E hy hy' hz hs hx he h2 h3 h5 _
    have hp : period ≤ 199674999606639329280 := by decide
    exact h y z S X E hy hy' hz (hs.trans_le hp) (hx.trans_le hp) (he.trans_le hp) h2 h3 h5
  · intro h y z S X E hy hy' hz _ _ _ h2 h3 h5
    by_cases b : Covered y z
    · exact point_of_covered b h3 X E
    have hp : 0 < period := by decide
    have H := h y z (S%period) (X%period) (E%period) hy hy' hz
      (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ period)]; exact h2)
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ period)]; exact h3)
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ period)]; exact h5) b
    exact point_period H (Nat.mod_modEq _ _) (Nat.mod_modEq _ _) (Nat.mod_modEq _ _)

end Octahedral.Cover
