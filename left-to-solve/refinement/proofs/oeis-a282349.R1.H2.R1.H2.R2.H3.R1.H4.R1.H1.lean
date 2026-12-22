import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1

-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H1
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Normalize the odd parts, keeping the extra factor of three only on the scale.
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/64fde956331904cdc073b6b91d1b5d90c5388cb0/lean/Extension

namespace PollockOdd

/-- The four compatible pairs of signs at the two odd primes. -/
theorem signs (b c : Bool) :
    ∃ u : ℕ, u^2 ≡ 1 [MOD 5811307335] ∧
      u%3=(if b then 1 else 2) ∧ u%5=(if c then 1 else 4) := by
  cases b <;> cases c
  · exact ⟨5811307334,by decide⟩
  · exact ⟨1162261466,by decide⟩
  · exact ⟨4649045869,by decide⟩
  · exact ⟨1,by decide⟩

theorem shift {S X E u s x e : ℕ}
    (hu : u^2 ≡ 1 [MOD 5811307335])
    (hs : s ≡ u*S [MOD 5811307335])
    (hx : x ≡ u*X [MOD 1937102445])
    (he : e ≡ E [MOD 1937102445]) (W v n q f g i M r : ℕ) (hm : M ∣ 5811307335)
    (good : n*(6*x^2+1)+2*n^3*(W*s)^2 ≡
      24*v*e+6*x*n^2*(W*s)+4*(f^3+g^3+i^3)*q^3*(W*s)^2+
      2*(f+g+i)*q+12*q*r [MOD M]) :
    n*(6*X^2+1)+2*n^3*(W*S)^2 ≡
      24*v*E+6*X*n^2*(W*S)+4*(f^3+g^3+i^3)*q^3*(W*S)^2+
      2*(f+g+i)*q+12*q*r [MOD M] := by
  have unit (t : ℕ) : u^2*t ≡ t [MOD 5811307335] := by
    simpa only [one_mul] using hu.mul_right t
  have mult {a b : ℕ} (h : a ≡ b [MOD 1937102445]) :
      6*a ≡ 6*b [MOD M] := (h.mul_left' 6).of_dvd (hm.trans (by decide))
  have hs2 : (W*s)^2 ≡ (W*S)^2 [MOD M] := by
    have h := (hs.mul_left W).pow 2
    rw [show (W*(u*S))^2=u^2*(W*S)^2 by ring] at h
    exact (h.trans (unit _)).of_dvd hm
  have hx2 : 6*x^2 ≡ 6*X^2 [MOD M] := by
    have h := hx.pow 2
    rw [mul_pow] at h
    exact mult (h.trans ((unit _).of_dvd (by decide)))
  have hxs : 6*x*n^2*(W*s) ≡ 6*X*n^2*(W*S) [MOD M] := by
    have h := hx.mul (hs.of_dvd (by decide))
    rw [show u*X*(u*S)=u^2*(X*S) by ring] at h
    have hm' := mult (h.trans ((unit _).of_dvd (by decide)))
    convert hm'.mul_right (n^2*W) using 1 <;> ring
  have he' : 24*v*e ≡ 24*v*E [MOD M] := by
    convert (mult he).mul_left (4*v) using 1 <;> ring
  have low := ((hx2.add_right 1).mul_left n).add (hs2.mul_left (2*n^3))
  have high := ((((he'.add hxs).add
    (hs2.mul_left (4*(f^3+g^3+i^3)*q^3))).add_right (2*(f+g+i)*q)).add_right (12*q*r))
  exact low.symm.trans (good.trans high)

end PollockOdd

theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1.H1 := by
  intro S X E h3 h5
  obtain ⟨u,hu,b,c⟩ := PollockOdd.signs (decide (S%3=1)) (decide (S%5≤2))
  refine ⟨u*S%5811307335,u*X%1937102445,E%1937102445,
    Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),?_,?_,?_⟩
  · rw [Nat.mod_mod_of_dvd _ (by decide : 3∣5811307335),Nat.mul_mod,b]
    have opt : S%3=1 ∨ S%3=2 := by omega
    rcases opt with r|r <;> rw [r] <;> decide
  · rw [Nat.mod_mod_of_dvd _ (by decide : 5∣5811307335),Nat.mul_mod,c]
    have opt : S%5=1 ∨ S%5=2 ∨ S%5=3 ∨ S%5=4 := by omega
    rcases opt with r|r|r|r <;> rw [r] <;> decide
  · exact PollockOdd.shift hu (Nat.mod_modEq _ _) (Nat.mod_modEq _ _) (Nat.mod_modEq _ _)
