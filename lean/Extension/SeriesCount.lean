import OctahedralSeries

/-!
The coefficient counts ordered tuples, not just the support.
Strict monotonicity lets us recover one index from each exponent.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Octahedral.Series

open PowerSeries
open scoped Classical

def Tuples (k n : ℕ) := {x : Fin k → ℕ // n = ∑ i, octahedral (x i)}

noncomputable def degrees (k n : ℕ) : Finset (Fin k →₀ ℕ) :=
  (Finset.univ.finsuppAntidiag n).filter (fun l => ∀ i, ∃ x, l i = octahedral x)

private theorem degrees_card (k n : ℕ) :
    coeff n (series^k) = (degrees k n).card := by
  have e : series^k = ∏ _ : Fin k, series := by simp
  rw [e,coeff_prod,degrees,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro l _
  split
  · rename_i h
    exact Finset.prod_eq_one (fun i _ => by simp [series,h i])
  · rename_i h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [series,hi])

private noncomputable def seqDeg {k : ℕ} (x : Fin k → ℕ) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => octahedral (x i)

private theorem seqDeg_at {k : ℕ} (x : Fin k → ℕ) (i : Fin k) :
    seqDeg x i = octahedral (x i) :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun t => octahedral (x t))) i

private noncomputable def toDeg {k n : ℕ} (x : Tuples k n) : ↥(degrees k n) :=
  ⟨seqDeg x.val,by
    refine Finset.mem_filter.mpr ⟨Finset.mem_finsuppAntidiag.mpr
      ⟨?_,Finset.subset_univ _⟩,fun i => ⟨_,seqDeg_at x.val i⟩⟩
    simpa only [seqDeg_at] using x.property.symm⟩

theorem ordered_bijection (k n : ℕ) : Nonempty (Tuples k n ≃ ↥(degrees k n)) := by
  refine ⟨Equiv.ofBijective toDeg ⟨?_,?_⟩⟩
  · intro x y h
    apply Subtype.ext
    funext i
    apply strictly_increasing.injective
    have e : seqDeg x.val = seqDeg y.val := congrArg Subtype.val h
    rw [← seqDeg_at,← seqDeg_at,e]
  · rintro ⟨l,hl⟩
    obtain ⟨hs,h⟩ := Finset.mem_filter.mp hl
    choose x hx using h
    have e := (Finset.mem_finsuppAntidiag.mp hs).1
    refine ⟨⟨x,by simpa only [hx] using e.symm⟩,Subtype.ext ?_⟩
    change seqDeg x = l
    ext i
    rw [seqDeg_at,hx]

theorem ordered_count (k n : ℕ) :
    coeff n (series^k) = Nat.card {x : Fin k → ℕ // n = ∑ i, octahedral (x i)} := by
  obtain ⟨e⟩ := ordered_bijection k n
  change _ = Nat.card (Tuples k n)
  rw [degrees_card,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

end Octahedral.Series
