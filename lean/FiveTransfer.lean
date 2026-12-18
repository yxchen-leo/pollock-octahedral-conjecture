import OctahedralFinite

set_option autoImplicit false

namespace Octahedral

/-- This is Q of the paper. -/
def shifted (i : ℕ) := octahedral (i+1)-1

theorem shifted_sum {k : ℕ} (t : Fin k → ℕ) :
    (∑ j, octahedral (t j+1)) = (∑ j, shifted (t j)) + k := by
  have h (j : Fin k) : octahedral (t j+1) = shifted (t j) + 1 := by
    have h := mono_oct (x:=1) (y:=t j+1) (by omega)
    change 1 ≤ _ at h
    unfold shifted
    omega
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

theorem shift_iff (k n : ℕ) :
    Positive k (n+k) ↔ ∃ t : Fin k → ℕ, n = ∑ j, shifted (t j) := by
  constructor
  · rintro ⟨t,ht,he⟩
    refine ⟨fun j => t j-1, ?_⟩
    suffices n+k = (∑ j, shifted (t j-1))+k from Nat.add_right_cancel this
    rw [← shifted_sum]
    simpa only [Nat.sub_add_cancel (ht _)] using he
  · rintro ⟨t,he⟩
    refine ⟨fun j => t j+1, fun j => Nat.succ_pos _, ?_⟩
    rw [shifted_sum, he]

theorem shifted_cutoff (i : ℕ) : shifted i < 2^38 ↔ i < 7442 := by
  unfold shifted
  constructor
  · intro h
    by_contra! hi
    have h' := mono_oct (x:=7443) (y:=i+1) (by omega)
    change 274886114019 ≤ _ at h'
    omega
  · intro h
    have h' := mono_oct (x:=i+1) (y:=7442) (by omega)
    change _ ≤ 274775332406 at h'
    omega

/-- Literal bit-set semantics of the first inclusion of Lemma 2.2. -/
def ShiftedFive : Prop :=
  ∀ n : ℕ, 14169 ≤ n → n < 2^38 → (iter shifted 7442 5).testBit n = true

theorem shifted_bit_iff (n : ℕ) (hn : n < 2^38) :
    (iter shifted 7442 5).testBit n = true ↔ Positive 5 (n+5) := by
  rw [mask_spec, shift_iff]
  constructor
  · rintro ⟨t,_,he⟩
    exact ⟨t,he⟩
  · rintro ⟨t,he⟩
    refine ⟨t,?_,he⟩
    intro j
    have h : shifted (t j) ≤ ∑ i, shifted (t i) :=
      Finset.single_le_sum (f := fun i => shifted (t i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact (shifted_cutoff _).mp (by omega)

theorem shift_five_iff : ShiftedFive ↔ PositiveFive := by
  constructor
  · intro bits n lo hi
    have h := (shifted_bit_iff (n-5) (by omega)).mp (bits (n-5) (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega : 5 ≤ n)] at h
  · intro five n lo hi
    exact (shifted_bit_iff n hi).mpr (five (n+5) (by omega) (by omega))

end Octahedral
