import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2

-- Step oeis-a282349.R1.H2.R1.H2.R2.H1
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Adapted by the author from OctahedralBase, OctahedralFinite and FourBands
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/v1.1.0/lean
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- The successive-gap idea was also used by @thehalvo (desk note 2498663).
--
-- The five intervals in the four-fold positive sumset are certified with
-- truncated bit masks. Every retained bit gives an actual representation.
-- Adding a fifth term across overlapping translates covers the long interval.
-- We allow zero for the separate short range from 11580 through 14173.

namespace PollockFive
open OMA.S_oeis_a282349

theorem oct_step (i : ℕ) :
    octahedral (i+1) = octahedral i + (2*i*(i+1)+1) := by
  unfold octahedral
  have eq : (i+1) * (2*(i+1)^2+1) = i*(2*i^2+1) + 3*(2*i*(i+1)+1) := by ring
  rw [eq, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]

theorem pos_cons {k n : ℕ} (h : ∃ f : Fin k → ℕ,
    (∀ j, 0 < f j) ∧ n = ∑ j, octahedral (f j)) (i : ℕ) (hi : 0 < i) :
    ∃ f : Fin (k+1) → ℕ, (∀ j, 0 < f j) ∧ octahedral i+n = ∑ j, octahedral (f j) := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨Fin.cons i f, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => simpa using hi
    | succ t => simpa using hf t
  · rw [Fin.sum_univ_succ]
    simp

def advance (f : ℕ → ℕ) (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => advance f bits i ||| (bits <<< f i)

def iter (f : ℕ → ℕ) (bound : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => advance f (iter f bound k) bound

def posval (i : ℕ) := octahedral (i+1)

/-- A mask bit is set precisely at a sum, with multiplicity ignored. -/
theorem advance_spec (f : ℕ → ℕ) (bits b n : ℕ) :
    (advance f bits b).testBit n = true ↔
    ∃ j < b, f j ≤ n ∧ bits.testBit (n-f j) = true := by
  induction b with
  | zero => simp [advance]
  | succ b ih =>
    rw [advance,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,ih]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨b,Nat.lt_succ_self _,h⟩
    · rintro ⟨j,hj,h⟩
      by_cases e : j=b
      · subst j; exact Or.inr h
      · exact Or.inl ⟨j,by omega,h⟩

theorem mask_spec (f : ℕ → ℕ) (b k n : ℕ) :
    (iter f b k).testBit n = true ↔
    ∃ t : Fin k → ℕ, (∀ j, t j < b) ∧ n = ∑ j, f (t j) := by
  induction k generalizing n with
  | zero =>
    rw [iter,Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl
      exact ⟨fun _ => 0, fun j => Fin.elim0 j, by simp⟩
    · rintro ⟨t,_,ht⟩
      simpa using ht
  | succ k ih =>
    rw [iter,advance_spec]
    constructor
    · rintro ⟨a,ha,h1,h2⟩
      obtain ⟨t,ht,h⟩ := (ih _).mp h2
      refine ⟨Fin.cons a t,?_,?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => simpa using ha
        | succ j => simpa using ht j
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ]
        omega
    · rintro ⟨t,ht,h⟩
      rw [Fin.sum_univ_succ] at h
      exact ⟨t 0,ht 0,by omega,(ih _).mpr
        ⟨fun j => t j.succ,fun j => ht j.succ,by simp only; omega⟩⟩

theorem run_bits {x a b n : ℕ}
    (h : (x >>> a) &&& ((1 <<< b)-1) = (1 <<< b)-1)
    (lo : a ≤ n) (hi : n < a+b) : x.testBit n = true := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  have hj : j < b := by omega
  have hh := congrArg (fun v : ℕ => v.testBit j) h
  simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight,decide_eq_true hj,Bool.and_true] at hh
  exact hh

def Positive (k n : ℕ) : Prop :=
  ∃ t : Fin k → ℕ, (∀ i, 0 < t i) ∧ n = ∑ i, octahedral (t i)

theorem extend_positive {k L U : ℕ} (H : ∀ n, L ≤ n → n ≤ U → Positive k n)
    (a : ℕ) (ha : 2*a*(a+1)+L ≤ U) :
    ∀ n, L+1 ≤ n → n ≤ U+octahedral (a+1) → Positive (k+1) n := by
  induction a with
  | zero =>
    intro n hn ht
    change n ≤ U+1 at ht
    have h := pos_cons (H (n-1) (by omega) (by omega)) 1 (by decide)
    change Positive (k+1) (1+(n-1)) at h
    rwa [show 1+(n-1)=n by omega] at h
  | succ a ih =>
    intro n hlo hhi
    by_cases h : n ≤ U+octahedral (a+1)
    · exact ih (by nlinarith) n hlo h
    · have he := oct_step (a+1)
      have h := pos_cons (H (n-octahedral (a+1+1)) (by omega) (by omega))
        (a+1+1) (by omega)
      rwa [Nat.add_sub_of_le (by omega : octahedral (a+1+1) ≤ n)] at h

def PositiveFive : Prop :=
  ∀ n : ℕ, 14174 ≤ n → n ≤ 274877906948 → Positive 5 n

set_option maxHeartbeats 4000000 in
theorem positive_bits :
    (iter posval 233 5 >>> 14174) &&& ((1 <<< 8374434)-1) = (1 <<< 8374434)-1 := by
  decide +kernel

theorem checked_five (n : ℕ) (hl : 14174 ≤ n) (hh : n ≤ 8388607) : Positive 5 n := by
  obtain ⟨t,_,he⟩ := (mask_spec posval 233 5 n).mp
    (run_bits positive_bits hl (by omega))
  exact ⟨fun j => t j+1,fun j => Nat.succ_pos _,he⟩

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

theorem nonnegative_five (n : ℕ) (lo : 11580 ≤ n) (hi : n ≤ 274877906943) :
    ∃ t : Fin 5 → ℕ, n = ∑ j, octahedral (t j) := by
  by_cases h : 14174 ≤ n
  · obtain ⟨t,_,he⟩ := all_five n h (by omega)
    exact ⟨t,he⟩
  have small : (iter octahedral 29 5 >>> 11580) &&& ((1 <<< 2594)-1) = (1 <<< 2594)-1 := by
    decide +kernel
  obtain ⟨t,_,he⟩ := (mask_spec octahedral 29 5 n).mp (run_bits small lo (by omega))
  exact ⟨t,he⟩

end PollockFive

theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2.H1 := by
  exact PollockFive.nonnegative_five
