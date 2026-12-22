import GridDecode

/-! The two-adic quotient, without division by four in a residue ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


theorem drop_terms {X n v w i S E D : ℕ}
    (e : 2 ∣ S) (p : 2 ∣ n) (h1 : 2^i ∣ 2*v) (h2 : 2^i ∣ 4*w) :
    4*2^i ∣ 24*v*E ∧ 4*2^i ∣ 6*X*n^2*(w*S) ∧
    4*2^i ∣ 2*n^3*(w*S)^2 ∧ 4*2^i ∣ 4*D*(w*S)^2 := by
  obtain ⟨s,rfl⟩ := e
  obtain ⟨a,rfl⟩ := p
  obtain ⟨m,hm⟩ := h1
  obtain ⟨k,hk⟩ := h2
  refine ⟨⟨3*m*E,?_⟩,⟨3*X*a^2*k*s,?_⟩,⟨4*a^3*k*w*s^2,?_⟩,⟨D*k*w*s^2,?_⟩⟩
  · rw [show 4*2^i*(3*m*E) = 12*(2^i*m)*E by ring,← hm]
    ring
  · rw [show 4*2^i*(3*X*a^2*k*s) = 12*X*a^2*(2^i*k)*s by ring,← hk]
    ring
  · rw [show 4*2^i*(4*a^3*k*w*s^2) = 16*a^3*(2^i*k)*w*s^2 by ring,← hk]
    ring
  · rw [show 4*2^i*(D*k*w*s^2) = 4*D*(2^i*k)*w*s^2 by ring,← hk]
    ring

theorem pass_two {wd S X : ℕ} (h : Admitted wd) (e : S%2=0)
    (he : 6*X^2+1 ≡ da wd [MOD 2^dp wd]) (E : ℕ) :
    Pass (chosen wd).f (qi wd) (nj wd) (vi wd) (wi wd*S) X E
      (4*2^prec wd) (binTarget wd) := by
  have h1 : 2^prec wd ∣ 2*vi wd := by
    rw [vi,mul_comm,← pow_succ]
    exact Nat.pow_dvd_pow 2 h.min1
  have h2 : 2^prec wd ∣ 4*wi wd := by
    rw [wi,show 4=2^2 by decide,← pow_add]
    have := h.min2
    have := h.dyadic
    apply Nat.pow_dvd_pow
    omega
  have a0 := (he.mul_left' (nj wd)).of_dvd h.stable
  obtain ⟨a,b,c,d⟩ := drop_terms (X:=X) (E:=E) (D:=cubes (chosen wd).f*(qi wd)^3)
    (Nat.dvd_of_mod_eq_zero e) h.parity h1 h2
  rw [← mul_assoc 4] at d
  have aux := ((Nat.modEq_zero_iff_dvd.mpr a).add
    (Nat.modEq_zero_iff_dvd.mpr b)).add (Nat.modEq_zero_iff_dvd.mpr d)
  have low := (a0.trans h.binary).add (Nat.modEq_zero_iff_dvd.mpr c)
  have hi := (aux.add_right (2*tot (chosen wd).f * qi wd)).add_right
    (12*qi wd*binTarget wd)
  unfold Pass lhs rhs
  refine low.trans (Nat.ModEq.trans ?_ hi.symm)
  convert Nat.ModEq.refl ((2*tot (chosen wd).f+12*binTarget wd)*qi wd)
    (n:=4*2^prec wd) using 1 <;> ring

end Octahedral.Grid
