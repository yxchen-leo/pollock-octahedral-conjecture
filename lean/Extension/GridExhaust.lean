import GridAssess
import GridStates
import GridAddress

/-!
Induction on the size of a square, preserving the states already
covered by ancestors. A terminal certificate must cover each required
bit. An internal node must cover the child containing the given point.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


private theorem next_square {l : List ℕ} {Y Z k y z bits fuel n : ℕ}
    (sq : InSquare Y Z (k+1) y z)
    (children : exhaust l fuel Y Z k bits && exhaust l fuel Y (Z+2^k) k bits &&
                exhaust l fuel (Y+2^k) Z k bits && exhaust l fuel (Y+2^k) (Z+2^k) k bits)
    {P : Prop}
    (ih : ∀ u v, InSquare u v k y z → exhaust l fuel u v k bits →
      bits.testBit n = true ∨ P) : bits.testBit n = true ∨ P := by
  simp only [Bool.and_eq_true] at children
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := children
  obtain ⟨hy,hy',hz,hz'⟩ := sq
  rw [pow_succ] at hy' hz'
  by_cases h : y < Y+2^k
  · by_cases g : z < Z+2^k
    · exact ih _ _ ⟨hy,h,hz,g⟩ a
    · exact ih _ _ ⟨hy,h,by omega,by omega⟩ b
  · by_cases g : z < Z+2^k
    · exact ih _ _ ⟨by omega,by omega,hz,g⟩ c
    · exact ih _ _ ⟨by omega,by omega,by omega,by omega⟩ d

private theorem scan_step {l : List ℕ} {Y Z k seen : ℕ}
    (ok : exhaust l (k+1) Y Z k seen) :
    let now := seen ||| collect l (address Y Z k)
    let d := k-1
    let w := 2^d
    (Nat.beq (Nat.land now target) target = true) ∨
    (exhaust l k Y Z d now && exhaust l k Y (Z+w) d now &&
    exhaust l k (Y+w) Z d now && exhaust l k (Y+w) (Z+w) d now) = true := by
  intro now d w
  have e : w = Nat.shiftLeft 1 d := (one_shift d).symm
  rw [e]
  rw [← Bool.or_eq_true]
  exact ok

private theorem include_now {l : List ℕ} {Y Z k seen y z X n : ℕ}
    (hy : y<2^27) (hz : z<2^28) (hn : n<50) (hk : k≤20) (sq : InSquare Y Z k y z)
    (h : (seen ||| collect l (address Y Z k)).testBit (query X n) = true ∨
        ∃ t ∈ l, CoversJob t y z X n) :
    seen.testBit (query X n) = true ∨ ∃ t ∈ l, CoversJob t y z X n := by
  rcases h with h|h
  · rcases hit_or h with h|h
    · exact Or.inl h
    obtain ⟨t,mem,eq,state⟩ := collect_hit h
    obtain ⟨der,b⟩ := states_sound hn state
    exact Or.inr ⟨t,mem,addr_hit hy hz hk sq eq,der,b⟩
  exact Or.inr h

theorem exhaust_sound {l : List ℕ} {Y Z k seen y z X n : ℕ}
    (hy : y<2^27) (hz : z<2^28) (hn : n<50)
    (hk : k≤20) (sq : InSquare Y Z k y z) (ok : exhaust l (k+1) Y Z k seen) :
    seen.testBit (query X n) = true ∨ ∃ t ∈ l, CoversJob t y z X n := by
  induction k generalizing Y Z seen with
  | zero =>
    apply include_now hy hz hn hk sq
    rcases scan_step ok with a|a
    · exact Or.inl (included_bit a (target_hit hn))
    · change (false && false && false && false) = true at a
      contradiction
  | succ k ih =>
    apply include_now hy hz hn hk sq
    rcases scan_step ok with a|a
    · exact Or.inl (included_bit a (target_hit hn))
    · exact next_square sq a (fun u v hs ht => ih (by omega) hs ht)

end Octahedral.Grid
