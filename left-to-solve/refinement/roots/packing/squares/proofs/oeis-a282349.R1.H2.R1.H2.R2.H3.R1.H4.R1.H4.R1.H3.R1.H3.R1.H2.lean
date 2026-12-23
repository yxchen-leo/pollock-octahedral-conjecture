import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1

-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H2
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- A disjoint family of squares of full area covers every lattice point.

theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro Y M N F inside unique area y z lo hi ht
  let rect := Finset.Ico Y M ×ˢ Finset.range N
  let cell := fun p : ℕ × ℕ × ℕ =>
    Finset.Ico p.1 (p.1+p.2.2) ×ˢ Finset.Ico p.2.1 (p.2.1+p.2.2)
  have hsub : F.biUnion cell ⊆ rect := by
    rintro ⟨i,j⟩ hn
    obtain ⟨p,hp,hm⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨ha,hb,hc⟩ := inside p hp
    simp only [cell,Finset.mem_product,Finset.mem_Ico] at hm
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨ha.trans hm.1.1,
      hm.1.2.trans_le hb⟩,Finset.mem_range.mpr (hm.2.2.trans_le hc)⟩
  have hd : (F : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint cell := by
    intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ x x'
    simp only [cell,Finset.mem_product,Finset.mem_Ico] at x x'
    exact ne (unique p hp q hq i j x.1.1 x.1.2 x.2.1 x.2.2 x'.1.1 x'.1.2 x'.2.1 x'.2.2)
  have same : (F.biUnion cell).card = rect.card := by
    rw [Finset.card_biUnion hd]
    simpa only [cell,rect,Finset.card_product,Nat.card_Ico,Nat.add_sub_cancel_left,
      Finset.card_range,sq] using area
  have he := Finset.eq_of_subset_of_card_le hsub same.ge
  have mem : (y,z) ∈ F.biUnion cell := by
    rw [he]
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨lo,hi⟩,Finset.mem_range.mpr ht⟩
  obtain ⟨p,hp,m⟩ := Finset.mem_biUnion.mp mem
  simp only [cell,Finset.mem_product,Finset.mem_Ico] at m
  exact ⟨p,hp,m.1.1,m.1.2,m.2.1,m.2.2⟩
