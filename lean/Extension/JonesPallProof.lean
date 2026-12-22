import SmallFactors
import ThreeBases

/-!
Unconditional proofs for the three primitive base forms and hence the
original finite list of 95 diagonal ternary forms.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Mordell

open Transfer

theorem solve_cert {D d t : ℕ} (hd : Domain D) {v : Choice}
    (hc : cert D d (t%period D) v = true) : Represented (base D) (d*t) := by
  obtain ⟨s,r,l,u⟩ := v
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨he,hd',hs,hl,hr,hi,hu,hcop,huc,hsm,hlm⟩,hm⟩,hj⟩ := hc
  have h4 : 4 ∣ period D := by unfold period; split_ifs <;> decide
  have hM : 0 < period D := by unfold period; split_ifs <;> decide
  have h2 : 2 ∣ period D := dvd_trans (by decide) h4
  have ht : t%2 = 1 := Eq.trans ((Nat.mod_modEq t (period D)).of_dvd h2).symm hi
  have ht0 : 0 < t := by omega
  have hr0 : 0 < r := by omega
  have co : t.Coprime (period D) :=
    (Nat.mod_modEq t (period D)).symm.gcd_eq.trans hcop
  obtain ⟨p,hgt,hp,hpt,hpu⟩ := get_prime (l*r*t) ht0 hM co
    (dvd_trans (dvd_mul_left _ 4) hsm) huc
  have hp2 : p%2 = 1 := Eq.trans (hpu.of_dvd h2).symm hu
  obtain ⟨a,ha⟩ := first_entry hpt ht hr hp2
  have hj' := (symbol_at ht hu hp2 h4 hsm hlm hpt hpu).trans hj
  obtain ⟨b,c,hc⟩ := last_entries hp (by positivity) hgt hj'
  have hp0 : 0 < p := hp.pos
  have hpos := matrix_pos (by exact_mod_cast hs) (by exact_mod_cast hr0)
    (by exact_mod_cast ht0) (by exact_mod_cast hl) (by exact_mod_cast hp0) ha hc
  have hdet := matrix_det ha hc
  apply to_base hd hpos
  · rw [hdet,← hd',Nat.cast_mul]
  · exact markers_sound hd (by omega) hm hpu ha hc
  · rw [← he]
    simp [value,matrix,bi,e₁]

theorem all_primitive {D : ℕ} (hd : Domain D) : PrimitiveResult D := by
  intro n h
  obtain ⟨d,t,v,rfl,hv⟩ := choices hd h
  exact solve_cert hd hv

theorem base_three : Regular (1,1,3) :=
  regular_of_primitive (D:=3) (Or.inl rfl) (all_primitive (Or.inl rfl))

theorem base_ten : Regular (1,2,5) :=
  regular_of_primitive (D:=10) (Or.inr (Or.inl rfl)) (all_primitive (Or.inr (Or.inl rfl)))

theorem base_thirty : Regular (1,3,10) :=
  regular_of_primitive (D:=30) (Or.inr (Or.inr rfl)) (all_primitive (Or.inr (Or.inr rfl)))

theorem bases : Split.Bases := ⟨base_three,base_ten,base_thirty⟩

theorem remaining : Transfer.Remaining := Split.remaining_of_bases bases

theorem all_forms : ∀ f ∈ listed, Regular f := table_regular remaining

theorem jonesPall : JonesPall := Split.jonesPall_of_bases bases

theorem h2 : H2 := regular_input jonesPall

/-- Named statements for the fourteen entries isolated by RegularTable. -/
theorem regular_1_6_16 : Regular (1,6,16) :=
  remaining (1,6,16) (by decide +kernel)

theorem regular_1_40_120 : Regular (1,40,120) :=
  remaining (1,40,120) (by decide +kernel)

theorem regular_1_1_24 : Regular (1,1,24) :=
  remaining (1,1,24) (by decide +kernel)

theorem regular_5_8_40 : Regular (5,8,40) :=
  remaining (5,8,40) (by decide +kernel)

theorem regular_1_1_16 : Regular (1,1,16) :=
  remaining (1,1,16) (by decide +kernel)

theorem regular_1_3_36 : Regular (1,3,36) :=
  remaining (1,3,36) (by decide +kernel)

theorem regular_1_4_36 : Regular (1,4,36) :=
  remaining (1,4,36) (by decide +kernel)

theorem regular_1_24_72 : Regular (1,24,72) :=
  remaining (1,24,72) (by decide +kernel)

theorem regular_8_9_24 : Regular (8,9,24) :=
  remaining (8,9,24) (by decide +kernel)

theorem regular_1_48_144 : Regular (1,48,144) :=
  remaining (1,48,144) (by decide +kernel)

theorem regular_1_2_32 : Regular (1,2,32) :=
  remaining (1,2,32) (by decide +kernel)

theorem regular_1_5_40 : Regular (1,5,40) :=
  remaining (1,5,40) (by decide +kernel)

theorem regular_1_5_25 : Regular (1,5,25) :=
  remaining (1,5,25) (by decide +kernel)

theorem regular_1_8_64 : Regular (1,8,64) :=
  remaining (1,8,64) (by decide +kernel)

end Octahedral.Mordell
