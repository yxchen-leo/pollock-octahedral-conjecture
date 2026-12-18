import FiveTransfer

/-!
A shorter finite calculation for Pollock's problem. The masks below may
omit representations. Each set bit must encode a genuine positive sum.
The generation of large numerals only supplies candidates. Kernel
conversion checks each numeral against the specified shifts and unions.
The four bounds on indices are 300, 384, 490, 641. Truncation separately
removes the term of index 300 in the first layer. Indices are positive.
The last step uses five intervals rather than the whole five-fold mask.
See docs/four-sum-bands.md for the intervals and the memory strategy.
-/

set_option autoImplicit false
namespace Octahedral.Bands

/-- A one-sided invariant. A zero bit carries no information. -/
def Sound (k x : ℕ) : Prop := ∀ n, x.testBit n = true → Positive k n

theorem empty (k : ℕ) : Sound k 0 := by
  intro n h
  simp at h

theorem seed : Sound 0 1 := by
  intro n h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  exact ⟨fun _ => 1,fun _ => Nat.one_pos,by simp [h]⟩

def addShifts (x base start : ℕ) : ℕ → ℕ
  | 0 => base
  | j+1 => addShifts x base start j ||| (x <<< posval (start+j))

theorem addShifts_ok {k x base : ℕ} (hx : Sound k x) (hb : Sound (k+1) base)
    (start count : ℕ) : Sound (k+1) (addShifts x base start count) := by
  induction count with
  | zero => exact hb
  | succ count ih =>
    intro n h
    rw [addShifts, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih n h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := pos_cons (hx _ h.2) (start + count + 1) (Nat.succ_pos _)
    change Positive (k+1) (posval (start + count) + (n-posval (start + count))) at hp
    rwa [Nat.add_sub_of_le h.1] at hp

/-- Discarding high bits preserves the invariant. -/
def batch (x base start count cap : ℕ) : ℕ :=
  (addShifts x base start count) &&& ((1 <<< cap)-1)

theorem sound_calc {k x base : ℕ} (hx : Sound k x) (hb : Sound (k+1) base)
    (start count cap : ℕ) : Sound (k+1) (batch x base start count cap) := by
  intro n h
  rw [batch, Nat.testBit_and, Bool.and_eq_true] at h
  exact addShifts_ok hx hb start count n h.1

theorem band {k x : ℕ} (hx : Sound k x) (L W : ℕ)
    (check : (x >>> L) &&& ((1 <<< W)-1) = (1 <<< W)-1)
    (n : ℕ) (lo : L ≤ n) (hi : n ≤ L+W-1) (hw : 0 < W) :
    Positive k n :=
  hx n (run_bits check lo (by omega))

/- Layer 1. Add positive indices 1 through 300. Keep bit positions below 18000001. -/

set_option maxHeartbeats 1800000 in
def b1_0 : {v : ℕ // Sound 1 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc seed (empty _) 0 150 18000001
    dsimp only [batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b1_1 : {v : ℕ // Sound 1 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc seed b1_0.property 150 150 18000001
    dsimp only [b1_0, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

/- Layer 2. Add positive indices 1 through 384. Keep bit positions below 48000000. -/

set_option maxHeartbeats 1800000 in
def b2_0 : {v : ℕ // Sound 2 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b1_1.property (empty _) 0 96 48000000
    dsimp only [b1_1, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b2_1 : {v : ℕ // Sound 2 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b1_1.property b2_0.property 96 96 48000000
    dsimp only [b1_1, b2_0, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b2_2 : {v : ℕ // Sound 2 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b1_1.property b2_1.property 192 96 48000000
    dsimp only [b1_1, b2_1, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b2_3 : {v : ℕ // Sound 2 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b1_1.property b2_2.property 288 96 48000000
    dsimp only [b1_1, b2_2, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

/- Layer 3. Add positive indices 1 through 490. Keep bit positions below 115000000. -/

set_option maxHeartbeats 1800000 in
def b3_0 : {v : ℕ // Sound 3 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b2_3.property (empty _) 0 64 115000000
    dsimp only [b2_3, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b3_1 : {v : ℕ // Sound 3 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b2_3.property b3_0.property 64 64 115000000
    dsimp only [b2_3, b3_0, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b3_2 : {v : ℕ // Sound 3 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b2_3.property b3_1.property 128 64 115000000
    dsimp only [b2_3, b3_1, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b3_3 : {v : ℕ // Sound 3 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b2_3.property b3_2.property 192 64 115000000
    dsimp only [b2_3, b3_2, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b3_4 : {v : ℕ // Sound 3 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b2_3.property b3_3.property 256 64 115000000
    dsimp only [b2_3, b3_3, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b3_5 : {v : ℕ // Sound 3 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b2_3.property b3_4.property 320 56 115000000
    dsimp only [b2_3, b3_4, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b3_6 : {v : ℕ // Sound 3 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b2_3.property b3_5.property 376 56 115000000
    dsimp only [b2_3, b3_5, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b3_7 : {v : ℕ // Sound 3 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b2_3.property b3_6.property 432 29 115000000
    dsimp only [b2_3, b3_6, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b3_8 : {v : ℕ // Sound 3 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b2_3.property b3_7.property 461 29 115000000
    dsimp only [b2_3, b3_7, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

/- Layer 4. Add positive indices 1 through 641. Keep bit positions below 176067297. -/

set_option maxHeartbeats 1800000 in
def b4_0 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property (empty _) 0 32 176067297
    dsimp only [b3_8, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_1 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_0.property 32 32 176067297
    dsimp only [b3_8, b4_0, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_2 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_1.property 64 32 176067297
    dsimp only [b3_8, b4_1, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_3 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_2.property 96 32 176067297
    dsimp only [b3_8, b4_2, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_4 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_3.property 128 32 176067297
    dsimp only [b3_8, b4_3, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_5 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_4.property 160 32 176067297
    dsimp only [b3_8, b4_4, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_6 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_5.property 192 32 176067297
    dsimp only [b3_8, b4_5, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_7 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_6.property 224 32 176067297
    dsimp only [b3_8, b4_6, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_8 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_7.property 256 32 176067297
    dsimp only [b3_8, b4_7, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_9 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_8.property 288 32 176067297
    dsimp only [b3_8, b4_8, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_10 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_9.property 320 32 176067297
    dsimp only [b3_8, b4_9, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_11 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_10.property 352 32 176067297
    dsimp only [b3_8, b4_10, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_12 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_11.property 384 26 176067297
    dsimp only [b3_8, b4_11, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_13 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_12.property 410 26 176067297
    dsimp only [b3_8, b4_12, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_14 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_13.property 436 26 176067297
    dsimp only [b3_8, b4_13, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_15 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_14.property 462 26 176067297
    dsimp only [b3_8, b4_14, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_16 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_15.property 488 26 176067297
    dsimp only [b3_8, b4_15, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_17 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_16.property 514 26 176067297
    dsimp only [b3_8, b4_16, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_18 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_17.property 540 21 176067297
    dsimp only [b3_8, b4_17, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_19 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_18.property 561 21 176067297
    dsimp only [b3_8, b4_18, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_20 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_19.property 582 21 176067297
    dsimp only [b3_8, b4_19, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_21 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_20.property 603 21 176067297
    dsimp only [b3_8, b4_20, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

set_option maxHeartbeats 1800000 in
def b4_22 : {v : ℕ // Sound 4 v} := by
  refine ⟨?v, ?h⟩
  case h =>
    have h := sound_calc b3_8.property b4_21.property 624 17 176067297
    dsimp only [b3_8, b4_21, batch, addShifts, posval, octahedral,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceOr,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMul, Nat.reduceAnd] at h
    exact h

/- Five bands in the four-fold sumset and their extensions. -/

theorem band1 : ∀ n : ℕ, 8111856 ≤ n → n ≤ 8164995 → Positive 4 n :=
  fun n hlo hhi => band b4_22.property 8111856 53140 (by decide +kernel) n hlo hhi (by decide)

theorem five1 : ∀ n : ℕ, 8111857 ≤ n → n ≤ 11052214 → Positive 5 n :=
  extend_positive band1 162 (by decide)

theorem band2 : ∀ n : ℕ, 8637417 ≤ n → n ≤ 8712978 → Positive 4 n :=
  fun n hlo hhi => band b4_22.property 8637417 75562 (by decide +kernel) n hlo hhi (by decide)

theorem five2 : ∀ n : ℕ, 8637418 ≤ n → n ≤ 13580632 → Positive 5 n :=
  extend_positive band2 193 (by decide)

theorem band3 : ∀ n : ℕ, 12712735 ≤ n → n ≤ 12855376 → Positive 4 n :=
  fun n hlo hhi => band b4_22.property 12712735 142642 (by decide +kernel) n hlo hhi (by decide)

theorem five3 : ∀ n : ℕ, 12712736 ≤ n → n ≤ 25544907 → Positive 5 n :=
  extend_positive band3 266 (by decide)

theorem band4 : ∀ n : ℕ, 21193243 ≤ n → n ≤ 21975905 → Positive 4 n :=
  fun n hlo hhi => band b4_22.property 21193243 782663 (by decide +kernel) n hlo hhi (by decide)

theorem five4 : ∀ n : ℕ, 21193244 ≤ n → n ≤ 185519031 → Positive 5 n :=
  extend_positive band4 625 (by decide)

theorem band5 : ∀ n : ℕ, 65285684 ≤ n → n ≤ 176067296 → Positive 4 n :=
  fun n hlo hhi => band b4_22.property 65285684 110781613 (by decide +kernel) n hlo hhi (by decide)

theorem five5 : ∀ n : ℕ, 65285685 ≤ n → n ≤ 275062181315 → Positive 5 n :=
  extend_positive band5 7442 (by decide)

theorem all_five : PositiveFive := by
  intro n lo hi
  by_cases a : n ≤ 8388607
  · exact checked_five n lo a
  by_cases b : n ≤ 11052214
  · exact five1 n (by omega) b
  by_cases c : n ≤ 13580632
  · exact five2 n (by omega) c
  by_cases d : n ≤ 25544907
  · exact five3 n (by omega) d
  by_cases e : n ≤ 185519031
  · exact five4 n (by omega) e
  exact five5 n (by omega) (by omega)

theorem shifted_five : ShiftedFive := shift_five_iff.mpr all_five

theorem nonnegative_five (n : ℕ) (lo : 11580 ≤ n) (hi : n ≤ 274877906943) :
    ∃ t : Fin 5 → ℕ, n = ∑ j, octahedral (t j) := by
  by_cases h : 14174 ≤ n
  · obtain ⟨t,_,he⟩ := all_five n h (by omega)
    exact ⟨t,he⟩
  have small : (iter octahedral 29 5 >>> 11580) &&& ((1 <<< 2594)-1) = (1 <<< 2594)-1 := by
    decide +kernel
  obtain ⟨t,_,he⟩ := (mask_spec octahedral 29 5 n).mp (run_bits small lo (by omega))
  exact ⟨t,he⟩

theorem finite_positive_closed (n : ℕ) (lo : 251 ≤ n) (hi : n ≤ 1475643280855662681412611) :
    Positive 7 n :=
  finite_positive all_five n lo hi

theorem finite_closed (n : ℕ) (hi : n ≤ 1475643280855662681412611) :
    ∃ t : Fin 7 → ℕ, n = ∑ j, octahedral (t j) := by
  by_cases h : n ≤ 250
  · exact small_zero h
  obtain ⟨t,_,he⟩ := finite_positive_closed n (by omega) hi
  exact ⟨t,he⟩

end Octahedral.Bands
