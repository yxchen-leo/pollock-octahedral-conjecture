import OctahedralSharp
import RegularTransfer
import FiveTransfer

set_option autoImplicit false

/- Type specifications only. The verifier compares each definition's
   value to the type of a theorem in a separate Lean environment. -/
namespace Octahedral

def pollock_positive : Prop :=
  JonesPall → H3 → ∀ n : ℕ, 251 ≤ n → Positive 7 n

def pollock : Prop :=
  JonesPall → H3 →
    ∀ n : ℕ, ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i)

def a131280 : Prop :=
  JonesPall → H3 →
    ∀ n : ℕ, ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n

def positive_exceptions : Prop :=
  JonesPall → H3 →
    exceptions.card = 85 ∧ ∀ n : ℕ, 0 < n → (n ∈ exceptions ↔ ¬Positive 7 n)

def shifted_five : Prop := ShiftedFive

def nonnegative_five : Prop :=
  ∀ n : ℕ, 11580 ≤ n → n ≤ 274877906943 →
    ∃ k : Fin 5 → ℕ, n = ∑ i, octahedral (k i)

def finite_checked : Prop :=
  ∀ n : ℕ, n ≤ 1475643280855662681412611 →
    (∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i)) ∧ (251 ≤ n → Positive 7 n)

def obstructions : Prop :=
  (¬ ∃ k : Fin 6 → ℕ, 17 = ∑ i, octahedral (k i)) ∧ ¬Positive 7 250

def exact_small_exceptions : Prop :=
  exceptions.card = 85 ∧ ∀ n : ℕ, (n ∈ exceptions ↔ 1 ≤ n ∧ n ≤ 250 ∧ ¬Positive 7 n)

end Octahedral
