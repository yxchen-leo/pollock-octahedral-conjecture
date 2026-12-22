import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1

-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H2
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Adapted from my GridTwo, GridCRT and GridPoint files. No positivity of the quotient is assumed.
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/64fde956331904cdc073b6b91d1b5d90c5388cb0/lean/Extension

namespace PollockRecover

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

theorem binary_transfer :
    ∀ W v n q f g i k D u S X E : ℕ, S%2=0 → D=X^2%256 → 2∣n →
    k≤8 → 2^k∣2*v → 2^k∣4*W →
    n*(6*D+1) ≡ (2*(f+g+i)+12*u)*q [MOD 4*2^k] →
    n*(6*X^2+1)+2*n^3*(W*S)^2 ≡
      24*v*E+6*X*n^2*(W*S)+4*(f^3+g^3+i^3)*q^3*(W*S)^2+2*(f+g+i)*q+12*q*u [MOD 4*2^k] := by
  intro W v n q f g i k D u S X E e hD p hk h1 h2 eq
  have a0 : n*(6*X^2+1) ≡ n*(6*D+1) [MOD 4*2^k] := by
    have h : X^2 ≡ D [MOD 256] := hD ▸ (Nat.mod_modEq _ 256).symm
    obtain ⟨j,hj⟩ := p
    have pow : 2^k ∣ 256 := Nat.pow_dvd_pow 2 hk
    have dv : 4*2^k ∣ (n*6)*256 := by
      rw [hj,show 2*j*6*256=4*256*(j*3) by ring]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ pow) _
    have aux := ((h.mul_left' (n*6)).of_dvd dv).add_right n
    convert aux using 1 <;> ring
  obtain ⟨a,b,c,d⟩ := drop_terms (X:=X) (E:=E)
    (D:=(f^3+g^3+i^3)*q^3) (Nat.dvd_of_mod_eq_zero e) p h1 h2
  rw [← mul_assoc 4] at d
  have aux := ((Nat.modEq_zero_iff_dvd.mpr a).add
    (Nat.modEq_zero_iff_dvd.mpr b)).add (Nat.modEq_zero_iff_dvd.mpr d)
  have low := (a0.trans eq).add (Nat.modEq_zero_iff_dvd.mpr c)
  have hi := (aux.add_right (2*(f+g+i)*q)).add_right (12*q*u)
  refine low.trans (Nat.ModEq.trans ?_ hi.symm)
  convert Nat.ModEq.refl ((2*(f+g+i)+12*u)*q) (n:=4*2^k) using 1 <;> ring

theorem integral_residue {a b d : ℕ} (h : a ≡ b [MOD d]) :
    ∃ r : ℕ, r < 311040 ∧ a ≡ b+d*r [MOD d*311040] := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp (Int.natCast_modEq_iff.mpr h.symm)
  let r := (t % 311040).toNat
  have hr : (r : ℤ) ≡ t [ZMOD 311040] := by
    unfold r
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    exact Int.mod_modEq _ _
  refine ⟨r,by unfold r; omega,?_⟩
  apply Int.natCast_modEq_iff.mp
  push_cast
  rw [ht]
  exact (hr.symm.mul_left' (c := (d : ℤ))).add_left b

private theorem cancel_quotient {a b d m n u r : ℕ}
    (h : a ≡ b+d*r [MOD m*n]) (hu : a ≡ b+d*u [MOD m*n])
    {c : ℕ} (hc : d = m*c) (hm : m ≠ 0) (hn : n.Coprime c) :
    r ≡ u [MOD n] := by
  have e : d*r ≡ d*u [MOD m*n] :=
    Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) (h.symm.trans hu)
  rw [hc,mul_assoc,mul_assoc] at e
  exact Nat.ModEq.cancel_left_of_coprime hn (Nat.ModEq.mul_left_cancel' hm e)

theorem join_residues {a c b i j u v w : ℕ} (hi : i ≤ 8) (hj : j ≤ 5)
    (h2 : a ≡ c+12*3^b*u [MOD 4*2^i])
    (h3 : a ≡ c+12*3^b*v [MOD 3*3^b*3^j])
    (h5 : a ≡ c+12*3^b*w [MOD 5]) :
    ∃ r : ℕ, r < 311040 ∧ a ≡ c+12*3^b*r [MOD 12*3^b*311040] ∧
      r ≡ u [MOD 2^i] ∧ r ≡ v [MOD 3^j] ∧ r ≡ w [MOD 5] := by
  have h0 : a ≡ c [MOD 12*3^b] := by
    rw [show 12*3^b = 4*(3*3^b) by ring,← Nat.modEq_and_modEq_iff_modEq_mul]
    · constructor
      · refine (h2.of_dvd (dvd_mul_right _ _)).trans ?_
        have hd : 4 ∣ 12*3^b*u := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
        simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hd).add_left c
      · refine (h3.of_dvd (dvd_mul_right _ _)).trans ?_
        have hd : 3*3^b ∣ 12*3^b*v :=
          dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right (by decide : 3 ∣ 12) _) _
        simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hd).add_left c
    · have cp : Nat.Coprime 4 3 := by decide
      exact cp.mul_right (cp.pow_right _)
  obtain ⟨r,hr,h⟩ := integral_residue h0
  have cp : Nat.Coprime 2 3 := by decide
  have c5 : Nat.Coprime 5 (12*3^b) :=
    (show Nat.Coprime 5 12 by decide).mul_right ((show Nat.Coprime 5 3 by decide).pow_right _)
  refine ⟨r,hr,h,?_,?_,?_⟩
  · have hd : 4*2^i ∣ 12*3^b*311040 :=
      Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by decide : 4 ∣ 12) _)
        ((Nat.pow_dvd_pow 2 hi).trans (by decide))
    exact cancel_quotient (h.of_dvd hd) h2 (c:=3*3^b) (by ring) (by decide)
      ((cp.mul_right (cp.pow_right _)).pow_left _)
  · have hd : 3*3^b*3^j ∣ 12*3^b*311040 :=
      Nat.mul_dvd_mul (Nat.mul_dvd_mul_right (by decide : 3 ∣ 12) _)
        ((Nat.pow_dvd_pow 3 hj).trans (by decide))
    exact cancel_quotient (h.of_dvd hd) h3 (c:=4) (by ring) (by positivity)
      ((show Nat.Coprime 3 4 by decide).pow_left _)
  · have hd : 5 ∣ 12*3^b*311040 := dvd_mul_of_dvd_right (by decide) _
    apply Nat.ModEq.cancel_left_of_coprime c5
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) ((h.of_dvd hd).symm.trans h5)

end PollockRecover

theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1.H2 := by
  intro W v b n k j u r t f g i S X E D hv parity square even hk hj dv dw q L T derivative h3 h5
  have h2 := PollockRecover.binary_transfer W v n q f g i k D u S X E
    parity square even hk dv dw derivative
  obtain ⟨m,hm,eq,d2,d3,d5⟩ :=
    PollockRecover.join_residues (a:=L) (c:=T) (b:=b) hk hj h2 h3 h5
  refine ⟨m,hm,d2,d3,d5,?_⟩
  dsimp only [L,T,q] at eq ⊢
  rw [show 805306368=24*(W*v) by rw [hv]]
  convert eq.mul_left' W using 1 <;> ring
