import GridDecode

/-!
Lane calculus for the bit-parallel geometry tests. Addition and
scaling are linear identities on the entire packed natural number.
Subtraction needs a pointwise inequality, and bitwise operations need
both arguments to fit the 96-bit width.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


def Fits (f : ℕ → ℕ) : Prop := ∀ t, f t < 2^96

theorem roll_cons (t : ℕ) (l : List ℕ) (f : ℕ → ℕ) :
    roll (t::l) f = 2^96 * roll l f + f t := by
  change f t + (roll l f <<< 96) = _
  rw [Nat.shiftLeft_eq,mul_comm,add_comm]

theorem roll_bit {l : List ℕ} {f : ℕ → ℕ} {i n t : ℕ} (h : Fits f)
    (ht : l[i]? = some t) (hn : n<96) :
    (roll l f).testBit (96*i+n) = (f t).testBit n := by
  induction l generalizing i with
  | nil => simp at ht
  | cons a l ih =>
    rw [roll_cons,Nat.testBit_two_pow_mul_add _ (h a)]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at ht
      simp only [ht,mul_zero,zero_add,if_pos hn]
    | succ i =>
      rw [if_neg (by omega : ¬ 96*(i+1)+n < 96),
        show 96*(i+1)+n-96=96*i+n by omega]
      exact ih ht

theorem roll_add (l : List ℕ) (f g : ℕ → ℕ) :
    roll l f + roll l g = roll l (fun t => f t + g t) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [roll_cons,roll_cons,roll_cons,← ih]
    ring

theorem roll_mul (l : List ℕ) (z : ℕ) (f : ℕ → ℕ) :
    z * roll l f = roll l (fun t => z*f t) := by
  induction l with
  | nil => exact mul_zero _
  | cons t l ih =>
    rw [roll_cons,roll_cons,← ih]
    ring

theorem roll_sub {l : List ℕ} {f g : ℕ → ℕ} (h : ∀ t, g t ≤ f t) :
    roll l f - roll l g = roll l (fun t => f t - g t) := by
  have e : roll l (fun t => f t - g t) + roll l g = roll l f := by
    rw [roll_add]
    simp only [Nat.sub_add_cancel (h _)]
  omega

theorem roll_and {l : List ℕ} {f g : ℕ → ℕ} (hf : Fits f) (hg : Fits g) :
    roll l f &&& roll l g = roll l (fun t => f t &&& g t) := by
  induction l with
  | nil => simp [roll]
  | cons t l ih =>
    apply Nat.eq_of_testBit_eq
    intro k
    rw [roll_cons,roll_cons,roll_cons,← ih,Nat.testBit_and,
        Nat.testBit_two_pow_mul_add _ (hf t),Nat.testBit_two_pow_mul_add _ (hg t),
        Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ (hg t))]
    split <;> rw [Nat.testBit_and]

theorem roll_xor {l : List ℕ} {f g : ℕ → ℕ} (hf : Fits f) (hg : Fits g) :
    roll l f ^^^ roll l g = roll l (fun t => f t ^^^ g t) := by
  induction l with
  | nil => simp [roll]
  | cons t l ih =>
    apply Nat.eq_of_testBit_eq
    intro k
    rw [roll_cons,roll_cons,roll_cons,← ih,Nat.testBit_xor,
        Nat.testBit_two_pow_mul_add _ (hf t),Nat.testBit_two_pow_mul_add _ (hg t),
        Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow (hf t) (hg t))]
    split <;> rw [Nat.testBit_xor]

theorem guard_eq : guard = 2^94 := rfl

def flag (b : Bool) := bif b then guard else 0

theorem flag_fits (b : ℕ → Bool) : Fits (fun t => flag (b t)) := by
  intro t
  change flag (b t) < 2^96
  cases b t <;> decide

theorem flag_and (v : Bool) (x : ℕ) :
    flag v &&& x = flag (v && x.testBit 94) := by
  cases v
  · exact Nat.zero_and _
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and]
  by_cases hn : 94=n
  · subst n
    simp only [flag,guard_eq,Bool.true_and,cond_true,Nat.testBit_two_pow_self]
    cases x.testBit 94 <;> decide
  · simp only [flag,guard_eq,Bool.true_and,cond_true,Nat.testBit_two_pow_of_ne hn,Bool.false_and]
    cases x.testBit 94 <;> simp [Nat.testBit_two_pow_of_ne hn]

theorem roll_gate {l : List ℕ} {f : ℕ → ℕ} {b : ℕ → Bool} (hf : Fits f) :
    roll l (fun t => flag (b t)) &&& roll l f =
      roll l (fun t => flag (b t && (f t).testBit 94)) := by
  rw [roll_and (flag_fits b) hf]
  simp only [flag_and]

theorem roll_extract {l : List ℕ} {b : ℕ → Bool} (val : ℕ) :
    (roll l (fun t => flag (b t)) >>> 94) * val =
      roll l (fun t => bif b t then val else 0) := by
  let f := fun t => bif b t then (1:ℕ) else 0
  have e : (fun t => flag (b t)) = (fun t => 2^94*f t) := by
    funext t
    unfold f
    cases b t <;> simp [flag,guard_eq]
  rw [e,← roll_mul,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (by decide),
    mul_comm,roll_mul]
  congr 1
  funext t
  unfold f
  cases b t <;> simp

end Octahedral.Grid
