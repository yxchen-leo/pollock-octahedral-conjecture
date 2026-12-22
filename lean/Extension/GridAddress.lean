import GridBox

/-! Addresses of the dyadic squares visited by the coverage check. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


structure InSquare (Y Z k y z : ℕ) : Prop where
  yl : Y ≤ y
  yh : y < Y+2^k
  zl : Z ≤ z
  zh : z < Z+2^k

theorem addr_hit {t Y Z k y z : ℕ} (hy : y<2^27) (hz : z<2^28)
    (hk : k≤20) (sq : InSquare Y Z k y z)
    (eq : Nat.land t 1152921504606846975 = address Y Z k) : Inside t y z := by
  have hY := sq.yl.trans_lt hy
  have hZ := sq.zl.trans_lt hz
  change t &&& (2^60-1) = Y + (Z <<< 27) + (k <<< 55) at eq
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq,Nat.shiftLeft_eq] at eq
  have by0 : baseY t = Y := by
    change t &&& (2^27-1) = Y
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have bz0 : baseZ t = Z := by
    change pick t 27 (spanBits 28) = Z
    rw [pick_eq]
    omega
  have ex : pick t 55 (spanBits 5) = k := by
    rw [pick_eq]
    omega
  have size : side t = 2^k := by
    change Nat.shiftLeft 1 (pick t 55 (spanBits 5) % 21) = _
    rw [ex,Nat.mod_eq_of_lt (by omega),one_shift]
  exact ⟨by rw [by0]; exact sq.yl,by rw [by0,size]; exact sq.yh,
    by rw [bz0]; exact sq.zl,by rw [bz0,size]; exact sq.zh⟩

theorem collect_hit {l : List ℕ} {ad n : ℕ} (hit : (collect l ad).testBit n) :
    ∃ t ∈ l, Nat.land t 1152921504606846975 = ad ∧ (states t).testBit n = true := by
  induction l with
  | nil =>
    change (0:ℕ).testBit n = true at hit
    simp at hit
  | cons t l ih =>
    change (bif Nat.beq (Nat.land t 1152921504606846975) ad then
      states t ||| collect l ad else collect l ad).testBit n = true at hit
    have use_tail (e : (collect l ad).testBit n) :
        ∃ x ∈ t::l, Nat.land x 1152921504606846975 = ad ∧ (states x).testBit n = true := by
      obtain ⟨x,h,h'⟩ := ih e
      exact ⟨x,List.mem_cons_of_mem _ h,h'⟩
    rcases hit_cond hit with ⟨g,h⟩|⟨_,h⟩
    · rcases hit_or h with h|h
      · exact ⟨t,List.mem_cons_self,eq_test g,h⟩
      · exact use_tail h
    · exact use_tail h

end Octahedral.Grid
