import GridRoll
import GridBox

/-!
The seven-bit and nine-bit derivative classes share the same mask.
A job with only seven known bits may never use a longer prefix.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


set_option maxRecDepth 8192

def CompatibleA (t X : ℕ) : Prop :=
  6*X^2+1 ≡ residueA t [MOD 128] ∧
  (exactA t=1 → 6*X^2+1 ≡ residueA t [MOD 512])

def enough (p t : ℕ) := Nat.ble p 7 || Nat.beq (exactA t) 1
def delta (p d t : ℕ) := residueA t % 2^p ^^^ d % 2^p
def compareA (p d t : ℕ) := guard - delta p d t

theorem exact_binary (t : ℕ) : exactA t = 0 ∨ exactA t = 1 := by
  have h : exactA t < 2 := pick_lt t 69 1
  omega

theorem roll_flags (l : List ℕ) (p : ℕ) :
    (bif Nat.ble p 7 then roll l (fun _ => 1) else roll l exactA) <<< 94 =
      roll l (fun t => flag (enough p t)) := by
  rw [Nat.shiftLeft_eq,mul_comm]
  unfold enough
  cases Nat.ble p 7
  · change 2^94 * roll l exactA = _
    rw [roll_mul]
    congr 1
    funext t
    rcases exact_binary t with e|e <;> rw [e] <;> decide
  · change 2^94 * roll l (fun _ => 1) = _
    rw [roll_mul]
    simp only [Bool.true_or,flag,cond_true,guard_eq,Nat.mul_one]

theorem delta_bound {p : ℕ} (hp : p≤9) (d t : ℕ) : delta p d t < guard := by
  have h : delta p d t < 2^p := Nat.xor_lt_two_pow
    (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
  rw [guard_eq]
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem fits_compareA (p d : ℕ) : Fits (compareA p d) := by
  intro t
  unfold compareA
  exact (Nat.sub_le ..).trans_lt (by decide : guard < 2^96)

theorem roll_compareA (l : List ℕ) (p d : ℕ) (hp : p≤9) :
    (roll l (fun _ => 1) <<< 94) -
      ((roll l residueA &&& (spanBits p * roll l (fun _ => 1))) ^^^
        ((d % 2^p) * roll l (fun _ => 1))) = roll l (compareA p d) := by
  have h1 : Fits residueA := fun t =>
    (show residueA t < 2^9 from pick_lt t 60 9).trans (by decide)
  have h2 : 2^p ≤ (2:ℕ)^96 := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : Fits (fun _ => spanBits p) := by
    intro t
    change spanBits p < 2^96
    rw [span_eq]
    have : 0 < (2:ℕ)^p := by positivity
    omega
  have h4 (x : ℕ) : x%2^p < 2^96 := (Nat.mod_lt _ (by positivity)).trans_le h2
  rw [Nat.shiftLeft_eq,mul_comm,roll_mul,roll_mul,roll_mul]
  simp only [mul_one]
  rw [roll_and h1 h3]
  simp only [span_eq,Nat.and_two_pow_sub_one_eq_mod]
  rw [roll_xor (fun t => h4 (residueA t)) (fun _ => h4 d)]
  exact roll_sub (f:=fun _ => guard) (g:=delta p d) (fun t => (delta_bound hp d t).le)

private theorem delta_zero {p d t : ℕ} (h : (compareA p d t).testBit 94) :
    residueA t ≡ d [MOD 2^p] := by
  have u : 2^94 ≤ compareA p d t := by
    by_contra! e
    rw [Nat.testBit_lt_two_pow e] at h
    contradiction
  rw [compareA,guard_eq] at u
  have e : delta p d t = 0 := by omega
  have a := congrArg (fun x => x ^^^ (d % 2^p)) e
  change (residueA t % 2^p ^^^ d % 2^p) ^^^ d % 2^p = 0 ^^^ d % 2^p at a
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] at a
  exact a

theorem derivative_match {t X p d : ℕ} (hp : p≤9) (h : CompatibleA t X)
    (precise : enough p t) (eq : (compareA p d t).testBit 94) :
    6*X^2+1 ≡ d [MOD 2^p] := by
  refine Nat.ModEq.trans ?_ (delta_zero eq)
  simp only [enough,Bool.or_eq_true,Nat.ble_eq] at precise
  rcases precise with g|g
  · exact h.1.of_dvd (Nat.pow_dvd_pow 2 (show p≤7 from g))
  · exact (h.2 (eq_test g)).of_dvd (Nat.pow_dvd_pow 2 hp)

end Octahedral.Grid
