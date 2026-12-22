module
public import Init

/-!
An independent statement of the main result and its sharp bounds.
Only Lean's base library is needed. The sum on the right has been
multiplied by three to avoid any use of division. Indices may repeat.
-/
@[expose] public section
set_option autoImplicit false
namespace PollockPolynomial

def Represents {k : Nat} (n : Nat) (x : Fin k → Nat) : Prop :=
  3*n = (List.ofFn fun i => 2*(x i)^3 + x i).sum

def Exactly (k n : Nat) : Prop :=
  ∃ x : Fin k → Nat, (∀ i, 0 < x i) ∧ Represents n x

def AtMost (k n : Nat) : Prop :=
  ∃ j ≤ k, Exactly j n

def omissions : List Nat :=
  [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15,
   16, 18, 19, 20, 21, 23, 24, 26, 28, 29, 31, 33, 34,
   36, 38, 39, 41, 44, 46, 47, 49, 51, 52, 54, 56, 57,
   59, 62, 64, 67, 69, 72, 74, 77, 82, 85, 87, 90, 92,
   95, 99, 100, 105, 110, 112, 117, 123, 125, 128, 130, 135, 138,
   143, 148, 153, 161, 166, 171, 174, 176, 178, 191, 196, 201, 204,
   209, 212, 214, 217, 219, 244, 250]

def Statement : Prop :=
  (∀ n : Nat, ∃ x : Fin 7 → Nat, Represents n x) ∧
  (∀ n : Nat, AtMost 7 n) ∧
  (∀ n : Nat, 251 ≤ n → Exactly 7 n) ∧
  (∀ k : Nat, (∀ n : Nat, ∃ x : Fin k → Nat, Represents n x) ↔ 7 ≤ k) ∧
  (∀ k : Nat, (∀ n : Nat, AtMost k n) ↔ 7 ≤ k) ∧
  (∀ N : Nat, (∀ n : Nat, N ≤ n → Exactly 7 n) ↔ 251 ≤ N) ∧
  (∀ k : Nat, AtMost k 17 ↔ 7 ≤ k) ∧
  ¬ Exactly 7 250 ∧
  omissions.Nodup ∧ omissions.length = 85 ∧
  (∀ n : Nat, n ∈ omissions ↔ 0 < n ∧ ¬ Exactly 7 n)

end PollockPolynomial
