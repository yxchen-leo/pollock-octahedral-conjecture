import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1

-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H3
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Carry local tests to higher precision by scaling all three coordinates together.
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/64fde956331904cdc073b6b91d1b5d90c5388cb0/lean/Extension

namespace PollockTail

/-- Keep the parity of a valuation above the threshold. -/
theorem lower {k d : ℕ} (hd : d≤k) :
    ∃ l a : ℕ, d≤l ∧ l≤d+1 ∧ k=l+2*a := by
  exact ⟨d+(k-d)%2,(k-d)/2,by omega,by omega,by omega⟩

theorem increase {x y z A B C h p k u e : ℕ}
    (sol : h*(A*x^2+B*y^2+C*z^2) ≡ p^k*u [MOD p^(k+e)]) (a : ℕ) :
    ∃ x y z : ℕ, h*(A*x^2+B*y^2+C*z^2) ≡ p^(k+2*a)*u [MOD p^(k+2*a+e)] := by
  refine ⟨x*p^a,y*p^a,z*p^a,?_⟩
  rw [show k+2*a+e=k+e+2*a by omega, pow_add p (k+e), pow_add p k (2*a),
      mul_comm 2 a, pow_mul]
  convert sol.mul_right' ((p^a)^2) using 1 <;> ring

end PollockTail

theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1.H3 := by
  intro p d D R m A B C h hD hm e check k u _ hu hunit link
  have lower : p^k*u ≡ R [MOD p^(min d (k+e))] := by
    have h1 : min d (k+e) ≤ min D (k+e) := by omega
    exact (link.of_dvd (pow_dvd_pow _ h1)).trans
      (hm.of_dvd (pow_dvd_pow _ (min_le_left _ _)))
  by_cases small : k≤d+1
  · exact check k u small hu hunit lower
  obtain ⟨l,a,dl,ll,rfl⟩ := PollockTail.lower (show d≤k by omega)
  have zeros (j : ℕ) (dj : d≤j) : p^j*u ≡ 0 [MOD p^d] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ dj) _)
  rw [min_eq_left (by omega : d≤l+2*a+e)] at lower
  have left : p^l*u ≡ R [MOD p^(min d (l+e))] := by
    rw [min_eq_left (by omega : d≤l+e)]
    exact ((zeros l dl).trans (zeros (l+2*a) (by omega)).symm).trans lower
  obtain ⟨x,y,z,rep⟩ := check l u ll hu hunit left
  exact PollockTail.increase rep a
