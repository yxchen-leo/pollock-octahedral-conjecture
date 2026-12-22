import SmallPrime

/-!
A list of possible prime classes for each factor d. Tests include
coprimality, the two leading-coefficient factorizations, both odd-prime
markers, the parity condition and the Jacobi-symbol equality.
-/
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
namespace Octahedral.Mordell

def divisors (D : ℕ) : List ℕ :=
  if D = 3 then [1,2,3,6] else if D = 10 then [1,2,5,10] else
    [1,2,3,5,6,10,15,30]

def row (D d i : ℕ) : Bool :=
  decide (i%2 = 1 ∧ (D = 10 ∨ i%3 ≠ 0) ∧ (D = 3 ∨ i%5 ≠ 0) ∧
    (d%3 ≠ 0 ∨ d*i%9 = 3) ∧
    (d%5 ≠ 0 ∨ (D = 10 ∧ (d*i%25 = 5 ∨ d*i%25 = 20)) ∨
      (D = 30 ∧ (d*i%25 = 10 ∨ d*i%25 = 15))) ∧
    (D = 30 → d*i%16 ≠ 2))

structure Choice where
  s : ℕ
  r : ℕ
  l : ℕ
  u : ℕ

def cert (D d i : ℕ) (v : Choice) : Bool :=
  let ⟨s,r,l,u⟩ := v
  let M := period D
  decide (s*r = d ∧ s*l = D ∧ 0 < s ∧ 0 < l ∧
    (r = 1 ∨ r = 2 ∧ s%2 = 1) ∧ i%2 = 1 ∧ u%2 = 1 ∧
    i.Coprime M ∧ u.Coprime M ∧ 4*s ∣ M ∧ 4*(l*r) ∣ M) &&
  markers D s r l i u && decide (symbol s r l i u = 1)

def attempts (D d : ℕ) : List Choice :=
  match D,d with
  | 3, 1 => [⟨1,1,3,1⟩, ⟨1,1,3,7⟩]
  | 3, 2 => [⟨1,2,3,1⟩, ⟨1,2,3,7⟩]
  | 3, 3 => [⟨3,1,1,1⟩]
  | 3, 6 => [⟨3,2,1,5⟩]
  | 10, 1 => [⟨1,1,10,7⟩]
  | 10, 2 => [⟨1,2,10,13⟩, ⟨2,1,5,1⟩, ⟨2,1,5,11⟩]
  | 10, 5 => [⟨5,1,2,1⟩, ⟨5,1,2,3⟩]
  | 10, 10 => [⟨5,2,2,1⟩, ⟨10,1,1,1⟩, ⟨10,1,1,3⟩]
  | 30, 1 => [⟨1,1,30,13⟩, ⟨1,1,30,43⟩]
  | 30, 2 => [⟨1,2,30,13⟩, ⟨2,1,15,11⟩]
  | 30, 3 => [⟨3,1,10,1⟩]
  | 30, 5 => [⟨5,1,6,17⟩, ⟨5,1,6,23⟩]
  | 30, 6 => [⟨3,2,10,11⟩, ⟨6,1,5,7⟩]
  | 30, 10 => [⟨5,2,6,17⟩, ⟨10,1,3,1⟩]
  | 30, 15 => [⟨15,1,2,7⟩, ⟨15,1,2,11⟩]
  | 30, 30 => [⟨15,2,2,7⟩, ⟨30,1,1,1⟩]
  | _, _ => []

def check_row (D d : ℕ) :=
  (List.range (period D)).all fun i =>
    !(row D d i) || (attempts D d).any (cert D d i)

theorem test_3_1 : check_row 3 1 = true := by decide +kernel
theorem test_3_2 : check_row 3 2 = true := by decide +kernel
theorem test_3_3 : check_row 3 3 = true := by decide +kernel
theorem test_3_6 : check_row 3 6 = true := by decide +kernel
theorem test_10_1 : check_row 10 1 = true := by decide +kernel
theorem test_10_2 : check_row 10 2 = true := by decide +kernel
theorem test_10_5 : check_row 10 5 = true := by decide +kernel
theorem test_10_10 : check_row 10 10 = true := by decide +kernel
theorem test_30_1 : check_row 30 1 = true := by decide +kernel
theorem test_30_2 : check_row 30 2 = true := by decide +kernel
theorem test_30_3 : check_row 30 3 = true := by decide +kernel
theorem test_30_5 : check_row 30 5 = true := by decide +kernel
theorem test_30_6 : check_row 30 6 = true := by decide +kernel
theorem test_30_10 : check_row 30 10 = true := by decide +kernel
theorem test_30_15 : check_row 30 15 = true := by decide +kernel
theorem test_30_30 : check_row 30 30 = true := by decide +kernel

theorem tested {D : ℕ} (hd : Domain D) :
    (divisors D).all (check_row D) = true := by
  rcases hd with rfl|rfl|rfl
  · norm_num [divisors, test_3_1, test_3_2, test_3_3, test_3_6]
  · norm_num [divisors, test_10_1, test_10_2, test_10_5, test_10_10]
  · norm_num [divisors, test_30_1, test_30_2, test_30_3, test_30_5, test_30_6, test_30_10, test_30_15, test_30_30]

end Octahedral.Mordell
