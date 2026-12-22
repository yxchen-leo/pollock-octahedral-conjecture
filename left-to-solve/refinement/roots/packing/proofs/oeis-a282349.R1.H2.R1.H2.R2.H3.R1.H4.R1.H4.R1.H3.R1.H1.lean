import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1

-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H1
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Weigh the largest available disjoint ternary residue classes.

namespace PollockDiscs

open Finset

def disc (a : ℕ × ℕ) : Finset ℕ := (range (3^19)).filter fun r => r%3^a.1=a.2

theorem disc_mem {r : ℕ} {a : ℕ × ℕ} :
    r ∈ disc a ↔ r<3^19 ∧ r%3^a.1=a.2 := by
  simp [disc]

theorem size_disc (a : ℕ × ℕ) (ha : a.1 ≤ 19) (hr : a.2<3^a.1) :
    (disc a).card=3^(19-a.1) := by
  let m := 3^a.1
  let n := 3^(19-a.1)
  let f := fun k : ℕ => a.2+m*k
  have pos : 0 < m := by unfold m; positivity
  have key : m*n=3^19 := by
    unfold m n
    rw [← pow_add, Nat.add_sub_of_le ha]
  have bij : Function.Injective f := by
    intro i j eq
    exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)
  have eq : disc a = (range n).image f := by
    ext r
    rw [disc_mem, mem_image]
    constructor
    · rintro ⟨h,s⟩
      refine ⟨r/m, mem_range.mpr ?_,?_⟩
      · apply (Nat.div_lt_iff_lt_mul pos).mpr
        rwa [mul_comm,key]
      · change r%m=a.2 at s
        exact (congrArg (fun x => x+m*(r/m)) s.symm).trans (Nat.mod_add_div r m)
    · rintro ⟨k,h,rfl⟩
      rw [mem_range] at h
      refine ⟨?_,?_⟩
      · change a.2+m*k<3^19
        have a1 : a.2+m*k < m*(k+1) := by
          rw [mul_add,mul_one,add_comm]
          exact Nat.add_lt_add_left hr _
        exact a1.trans_le ((Nat.mul_le_mul_left m h).trans_eq key)
      · change (a.2+m*k)%m=a.2
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [eq,card_image_of_injective _ bij,card_range]

theorem prefix_mod {a b u : ℕ} (h : a≤b) :
    u % 3^b % 3^a = u % 3^a :=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 h)

theorem measure {L : ℕ} {F : Finset (ℕ × ℕ)} (hl : L<729)
    (valid : ∀ a ∈ F, 6≤a.1 ∧ a.1≤19 ∧ a.2<3^a.1 ∧ a.2%729=L)
    (free : ∀ a ∈ F, ∀ b ∈ F, a.1≤b.1 → b.2%3^a.1=a.2 → a=b) :
    F.biUnion disc = disc (6,L) ↔ ∑ a ∈ F, 3^(19-a.1) = (3:ℕ)^13 := by
  have sub : F.biUnion disc ⊆ disc (6,L) := by
    intro r hr
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp hr
    obtain ⟨lt,z⟩ := disc_mem.mp h
    obtain ⟨ge,_,_,e⟩ := valid a ha
    exact disc_mem.mpr ⟨lt, (prefix_mod (u:=r) ge).symm.trans
      ((congrArg (fun v => v%729) z).trans e)⟩
  have apart : (F : Set (ℕ × ℕ)).PairwiseDisjoint disc := by
    intro a ha b hb ne
    refine disjoint_left.mpr ?_
    intro r x y
    have i := (disc_mem.mp x).2
    have j := (disc_mem.mp y).2
    apply ne
    rcases le_total a.1 b.1 with u|u
    · exact free a ha b hb u (by rw [← j,prefix_mod u,i])
    · exact (free b hb a ha u (by rw [← i,prefix_mod u,j])).symm
  have size : (F.biUnion disc).card = ∑ a ∈ F, 3^(19-a.1) := by
    rw [card_biUnion apart]
    exact sum_congr rfl fun a ha => size_disc a (valid a ha).2.1 (valid a ha).2.2.1
  have total : (disc (6,L)).card=3^13 := size_disc (6,L) (by decide : (6:ℕ)≤19) hl
  rw [← size,← total]
  exact ⟨congrArg Finset.card,fun h => eq_of_subset_of_card_le sub h.ge⟩

end PollockDiscs

open PollockDiscs in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro L W hl stable
  classical
  constructor
  · intro covers
    let fits : (ℕ × ℕ) → Prop := fun a =>
      6≤a.1 ∧ a.1≤19 ∧ a.2<3^a.1 ∧ a.2%729=L ∧ W a.1 a.2 ∧
        ∀ t : ℕ, 6≤t → t<a.1 → ¬ W t a.2
    let F := ((Finset.range 20) ×ˢ (Finset.range (3^19))).filter fits
    have fit {a : ℕ × ℕ} (h : a∈F) : fits a := (Finset.mem_filter.mp h).2
    have small : ∀ a ∈ F, 6≤a.1 ∧ a.1≤19 ∧ a.2<3^a.1 ∧ a.2%729=L := by
      intro a ha
      obtain ⟨g,h,i,j,_⟩ := fit ha
      exact ⟨g,h,i,j⟩
    have free : ∀ a ∈ F, ∀ b ∈ F, a.1≤b.1 → b.2%3^a.1=a.2 → a=b := by
      intro a ha b hb le e
      obtain ⟨ge,lt,_,_,yes,_⟩ := fit ha
      obtain ⟨_,_,eb,_,_,first⟩ := fit hb
      rcases le.eq_or_lt with f|f
      · rw [f,Nat.mod_eq_of_lt eb] at e
        exact Prod.ext f e.symm
      · have cong : a.2 ≡ b.2 [MOD 3^a.1] := by
          rw [← e]
          exact Nat.mod_modEq _ _
        exact (first a.1 ge f (stable _ _ _ lt cong yes)).elim
    refine ⟨F,fun a ha => ⟨(fit ha).1,(fit ha).2.1,(fit ha).2.2.1,
      (fit ha).2.2.2.1,(fit ha).2.2.2.2.1⟩,free,(measure hl small free).mp ?_⟩
    ext u
    rw [Finset.mem_biUnion,disc_mem]
    constructor
    · rintro ⟨a,ha,h⟩
      obtain ⟨ge,_,_,l⟩ := small a ha
      obtain ⟨lt,z⟩ := disc_mem.mp h
      exact ⟨lt,(prefix_mod (u:=u) ge).symm.trans ((congrArg (fun v => v%729) z).trans l)⟩
    · rintro ⟨lt,e⟩
      have ex : ∃ t : ℕ, 6≤t ∧ t≤19 ∧ W t u := covers u lt e
      let t := Nat.find ex
      obtain ⟨(ge : 6≤t),le,ok⟩ := Nat.find_spec ex
      let r := u%3^t
      have hr : r<3^t := Nat.mod_lt _ (by positivity)
      have h : r<3^19 := hr.trans_le (Nat.pow_le_pow_right (by decide) le)
      have ru : r ≡ u [MOD 3^t] := Nat.mod_modEq _ _
      refine ⟨(t,r),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by change t<20; omega),Finset.mem_range.mpr h⟩,?_⟩,
        disc_mem.mpr ⟨lt,rfl⟩⟩
      refine ⟨ge,le,hr,(prefix_mod (u:=u) ge).trans e,stable t u r le ru.symm ok,?_⟩
      intro s gs st hs
      have sl : s≤19 := (show s<t from st).le.trans le
      exact Nat.find_min ex st ⟨gs,sl,stable s r u sl (ru.of_dvd (Nat.pow_dvd_pow 3 st.le)) hs⟩
  · rintro ⟨F,h,free,total⟩ u lt e
    have small : ∀ a ∈ F, 6≤a.1 ∧ a.1≤19 ∧ a.2<3^a.1 ∧ a.2%729=L := by
      intro a ha
      obtain ⟨g,x,y,z,_⟩ := h a ha
      exact ⟨g,x,y,z⟩
    have hu : u∈F.biUnion disc := by
      rw [(measure hl small free).mpr total]
      exact disc_mem.mpr ⟨lt,e⟩
    obtain ⟨a,ha,hit⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨ge,le,_,_,yes⟩ := h a ha
    refine ⟨a.1,ge,le,stable a.1 a.2 u le ?_ yes⟩
    rw [← (disc_mem.mp hit).2]
    exact Nat.mod_modEq _ _
