import SmallCandidates

/-!
Split off the common divisor of n and the relevant squarefree modulus.
The residue of the remaining factor t supplies the input to the finite table.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Mordell

def radical (D : ℕ) := if D = 3 then 6 else if D = 10 then 10 else 30

theorem rad_dvd {D d : ℕ} (hd : Domain D) (he : d ∣ radical D) : d ∈ divisors D := by
  have hle := Nat.le_of_dvd (show 0 < radical D by unfold radical; split_ifs <;> decide) he
  have hlt : d < 31 := by unfold radical at hle; split_ifs at hle <;> omega
  have test : ∀ i : Fin 31, i.val ∣ radical D → i.val ∈ divisors D := by
    rcases hd with rfl|rfl|rfl <;> decide +kernel
  exact test ⟨d,hlt⟩ he

theorem unit_of_part {q d t R M : ℕ} (hr : q ∣ R) (hm : q ∣ M)
    (h : Nat.gcd (d*t) R = d) (hn : (d*t)%(q*q) ≠ 0) : (t%M)%q ≠ 0 := by
  intro hz
  have hq : q ∣ t :=
    Nat.dvd_of_mod_eq_zero (Eq.trans ((Nat.mod_modEq t M).of_dvd hm).symm hz)
  have hqd : q ∣ d := by
    have h' := Nat.dvd_gcd (dvd_mul_of_dvd_right hq d) hr
    rwa [h] at h'
  exact hn (Nat.mod_eq_zero_of_dvd (mul_dvd_mul hqd hq))

theorem part_value {q d M : ℕ} (t : ℕ) (hd : d%q = 0) (hm : q ∣ M) :
    d*(t%M)%(q*q) = d*t%(q*q) :=
  (Nat.ModEq.mul_left' d (Nat.mod_modEq t M)).of_dvd
    (mul_dvd_mul (Nat.dvd_of_mod_eq_zero hd) hm)

theorem selected {D d t : ℕ} (hd : Domain D) (h : allowed D (d*t))
    (hg : Nat.gcd (d*t) (radical D) = d) : row D d (t%period D) = true := by
  obtain ⟨h4,⟨h3,h5⟩,h16⟩ := h
  have he : d ∣ radical D := by rw [← hg]; exact Nat.gcd_dvd_right _ _
  have h2 := unit_of_part (q:=2)
    (show 2 ∣ radical D by unfold radical; split_ifs <;> decide)
    (show 2 ∣ period D by unfold period; split_ifs <;> decide) hg h4
  unfold row
  rw [decide_eq_true_eq]
  refine ⟨by omega,?_,?_,?_,?_,?_⟩
  · by_cases hD : D = 10
    · exact Or.inl hD
    right
    have hn : (d*t)%9 ≠ 0 := by omega
    exact unit_of_part (q:=3)
      (by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide)
      (by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide) hg hn
  · by_cases hD : D = 3
    · exact Or.inl hD
    right
    have hn : (d*t)%25 ≠ 0 := by omega
    exact unit_of_part (q:=5)
      (by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide)
      (by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide) hg hn
  · by_cases hq : d%3 = 0
    · have hR := dvd_trans (Nat.dvd_of_mod_eq_zero hq) he
      have hD : D ≠ 10 := by rintro rfl; exact (by decide : ¬3 ∣ radical 10) hR
      have hm : 3 ∣ period D := by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide
      have hv : (d*t)%3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hq) t)
      exact Or.inr (Eq.trans (part_value t hq hm) ((h3.resolve_left hD).resolve_left (not_not.mpr hv)))
    exact Or.inl hq
  · by_cases hq : d%5 = 0
    · have hR := dvd_trans (Nat.dvd_of_mod_eq_zero hq) he
      have hD : D ≠ 3 := by rintro rfl; exact (by decide : ¬5 ∣ radical 3) hR
      have hm : 5 ∣ period D := by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide
      have hv : (d*t)%5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hq) t)
      have hw : d*(t%period D)%25 = d*t%25 := part_value t hq hm
      rw [hw]
      exact Or.inr ((h5.resolve_left hD).resolve_left (not_not.mpr hv))
    exact Or.inl hq
  · intro hD
    subst D
    have ev : d*(t%period 30)%16 = d*t%16 :=
      ((Nat.mod_modEq t (period 30)).of_dvd (by decide : 16 ∣ period 30)).mul_left d
    rw [ev]
    exact h16 rfl

theorem choices {D n : ℕ} (hd : Domain D) (h : allowed D n) :
    ∃ d t v, n = d*t ∧ cert D d (t%period D) v = true := by
  generalize hg : Nat.gcd n (radical D) = d
  obtain ⟨t,rfl⟩ : d ∣ n := hg ▸ Nat.gcd_dvd_left _ _
  have hmem := rad_dvd hd (show d ∣ radical D from hg ▸ Nat.gcd_dvd_right _ _)
  have hr := selected hd h hg
  have hm : 0 < period D := by unfold period; split_ifs <;> decide
  have hrow := List.all_eq_true.mp (tested hd) d hmem
  have ok := List.all_eq_true.mp hrow (t%period D) (List.mem_range.mpr (Nat.mod_lt _ hm))
  simp only [hr,Bool.not_true,Bool.false_or,List.any_eq_true] at ok
  obtain ⟨v,_,hv⟩ := ok
  exact ⟨d,t,v,rfl,hv⟩

end Octahedral.Mordell
