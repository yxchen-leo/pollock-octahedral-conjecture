import LocalEntry

/-!
Joining the three low-precision tests. The quotient can be negative.
It is chosen modulo the full modulus only after integrality is proved.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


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

end Octahedral.Grid
