import SevenRows

/-! Unconditional regularity of x² + y² + 21 z². -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Octahedral.Seven

open Transfer Mordell

theorem row_solution {d t : ℕ} {v : Proposal} (hc : validRow d (t%168) v = true) :
    Represented baseForm (d*t) := by
  obtain ⟨k,s,r,l,u⟩ := v
  simp only [validRow,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨he,hd,hs,hl,hk,hr,hi,hu,hcop,huc,hsm,hlm⟩,h3⟩,h7⟩,hj⟩ := hc
  have ht : t%2 = 1 := by omega
  have ht0 : 0 < t := by omega
  have hr0 : 0 < r := by omega
  have hk0 : 0 < k := by omega
  have co : t.Coprime 168 := (Nat.mod_modEq t 168).symm.gcd_eq.trans hcop
  obtain ⟨p,hgt,hp,hpt,hpu⟩ := get_prime (l*r*t) ht0 (by decide) co
    (dvd_trans (dvd_mul_left _ 4) hsm) huc
  have hp2 : p%2 = 1 := Eq.trans (hpu.of_dvd (by decide : 2 ∣ 168)).symm hu
  obtain ⟨a,ha⟩ := first_entry hpt ht hr hp2
  push_cast at ha
  have eh : (k*a)*(r:ℤ)*t = k*(p+(k:ℤ)*s) := by
    linear_combination (k:ℤ)*ha
  have hj' := (symbol_at ht hu hp2 (by decide : 4 ∣ 168) hsm hlm hpt hpu).trans hj
  obtain ⟨b,c,hc⟩ := last_entries hp (by positivity) hgt hj'
  obtain ⟨b',c',ec⟩ := adjust (k:=k) (by omega) (by omega) (by omega) hc
  have hp0 : 0 < p := hp.pos
  have hpos := form_pos (by exact_mod_cast hs) (by exact_mod_cast hr0)
    (by exact_mod_cast ht0) (by exact_mod_cast hl) (by exact_mod_cast hk0)
    (by exact_mod_cast hp0) eh ec
  apply to_diagonal hpos
  · rw [form_det eh ec,← Nat.cast_mul,hd]
    rfl
  · exact markers h3 h7 hpu eh ec
  · rw [← he]
    simp [value,form,bi,e₁]

theorem represent_unscaled {n : ℕ} (h : Unscaled n) : Represented baseForm n := by
  obtain ⟨d,t,v,rfl,g⟩ := find_row h
  exact row_solution g

private def guard7 (n : ℕ) := decide (n=21 ∨ n=35 ∨ n=42)
private theorem local3 : check_odd baseForm 3 guard3 = true := by decide +kernel
private theorem local7 : check_odd baseForm 7 guard7 = true := by decide +kernel

theorem local2 (x y z : ℕ) :
    val baseForm x y z % 8 ≠ 3 ∧
    (val baseForm x y z % 4 = 0 → 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z) := by
  have h : grid 4 (fun a b c => decide
    (val baseForm a b c % 8 ≠ 3 ∧
     (val baseForm a b c % 4 = 0 → 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c))) := by decide +kernel
  have hr := of_decide_eq_true (grid_at h (by decide) x y z)
  have e := valPeriod baseForm x y z (m:=8) (p:=4) (by decide) (by decide)
  have e' := e.of_dvd (show 4 ∣ 8 by decide)
  unfold Nat.ModEq at e e'
  rw [e,e'] at hr
  omega

theorem descend (n : ℕ) (h : Local baseForm n) : Represented baseForm n := by
  by_cases hz : n = 0
  · exact ⟨0,0,0,by simp [val,hz]⟩
  by_cases h2 : n%4 = 0
  · obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero h2
    exact scale_result 2 (descend u (divide_local (p:=2) (k:=4) (by decide)
      (by decide) h h2 (fun x y z => (local2 x y z).2)))
  by_cases h3 : n%9 = 0
  · obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero h3
    exact scale_result 3 (descend u (divide_odd (by decide) local3 h))
  by_cases h7 : n%49 = 0
  · obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero h7
    exact scale_result 7 (descend u (divide_odd (by decide) local7 h))
  apply represent_unscaled
  refine ⟨h2,?_,?_,?_⟩
  · obtain ⟨x,y,z,e⟩ := h 8 (by decide)
    exact fun he => (local2 x y z).1 (Eq.trans e he)
  · by_cases he : n%3 = 0
    · exact .inr (of_decide_eq_true (take_odd (by decide) local3 h he h3))
    · exact .inl he
  · by_cases he : n%7 = 0
    · exact .inr (of_decide_eq_true (take_odd (by decide) local7 h he h7))
    · exact .inl he
termination_by n
decreasing_by all_goals omega

theorem regular_1_1_21 : Regular (1,1,21) := fun n h => descend n h

end Octahedral.Seven
