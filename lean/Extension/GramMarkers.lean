import GramMoves

/-!
Distinguishing a ternary lattice by values and by determinants of
two-vector Gram matrices. A two-vector determinant is a value of
the adjugate on a cross product. This reduces each finite residue test
from six variables to three.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Mordell

def minor (P : Gram) (u v : Point) :=
  value P u * value P v - (bi P u v)^2

def adj (P : Gram) : Gram :=
  ⟨P.b*P.c-P.f^2,P.a*P.c-P.g^2,P.a*P.b-P.h^2,
   P.g*P.h-P.a*P.f,P.f*P.h-P.b*P.g,P.f*P.g-P.c*P.h⟩

def cross (u v : Point) : Point :=
  ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩

theorem minor_eq (P : Gram) (u v : Point) :
    minor P u v = value (adj P) (cross u v) := by
  unfold minor value
  simp only [adj,cross,bi]
  ring

structure Mark (D : ℤ) (P : Gram) : Prop where
  atTwo : D = 10 → ∃ u, value P u % 2 = 1
  atThree : D ≠ 10 → ∃ u v, minor P u v % 3 = 1
  atFive : D ≠ 3 → ∃ u v, minor P u v % 5 = 2 ∨ minor P u v % 5 = 3

theorem mark_goes {D : ℤ} {P Q : Gram} (h : Goes P Q) (m : Mark D P) : Mark D Q := by
  obtain ⟨T,hT⟩ := h.transport
  have he (u v : Point) : minor Q (T u) (T v) = minor P u v := by
    simp only [minor,value,hT]
  constructor
  · intro hd
    obtain ⟨u,hu⟩ := m.atTwo hd
    exact ⟨T u,(congrArg (·%2) (hT u u)).trans hu⟩
  · intro hd
    obtain ⟨u,v,hu⟩ := m.atThree hd
    exact ⟨T u,T v,by rw [he]; exact hu⟩
  · intro hd
    obtain ⟨u,v,hu⟩ := m.atFive hd
    exact ⟨T u,T v,by rw [he]; exact hu⟩

theorem value_mod (P : Gram) {k : ℤ} {u v : Point}
    (x : u.x ≡ v.x [ZMOD k]) (y : u.y ≡ v.y [ZMOD k]) (z : u.z ≡ v.z [ZMOD k]) :
    value P u ≡ value P v [ZMOD k] := by
  exact ((((((x.mul_left P.a).mul x).add ((y.mul_left P.b).mul y)).add
    ((z.mul_left P.c).mul z)).add (((y.mul z).add (z.mul y)).mul_left P.f)).add
    (((z.mul x).add (x.mul z)).mul_left P.g)).add (((x.mul y).add (y.mul x)).mul_left P.h)

def seen (P : Gram) (k : ℕ) (r : ℤ) : Bool :=
  !(Transfer.grid k fun a b c => decide (value P ⟨a,b,c⟩ % k ≠ r))

theorem seen_of {P : Gram} {k : ℕ} {r : ℤ} {u : Point} (hk : 0 < k)
    (h : value P u % k = r) : seen P k r = true := by
  unfold seen
  simp only [Bool.not_eq_true']
  by_contra he
  have ht := Transfer.grid_at (Bool.eq_true_of_not_eq_false he) hk
    (u.x%k).toNat (u.y%k).toNat (u.z%k).toNat
  have rep (x : ℤ) : (((x%k).toNat % k:ℕ):ℤ) ≡ x [ZMOD k] := by
    have hp : (0:ℤ) < k := by omega
    have lt := Int.emod_lt_of_pos x hp
    have nn := Int.emod_nonneg x hp.ne'
    rw [Nat.mod_eq_of_lt (by omega : (x%k).toNat < k),Int.toNat_of_nonneg nn]
    exact Int.mod_modEq _ _
  apply (of_decide_eq_true ht)
  exact Eq.trans (value_mod P (u:=⟨_,_,_⟩) (v:=u) (rep _) (rep _) (rep _)) h

def passes (D : ℤ) (P : Gram) : Bool :=
  (if D == 10 then seen P 2 1 else seen (adj P) 3 1) &&
  (D == 3 || seen (adj P) 5 2 || seen (adj P) 5 3)

theorem passes_of {D : ℤ} {P : Gram} (h : Mark D P) : passes D P = true := by
  unfold passes
  rw [Bool.and_eq_true]
  constructor
  · split
    · obtain ⟨u,hu⟩ := h.atTwo (by simpa using ‹(D == 10) = true›)
      exact seen_of (by decide) hu
    · obtain ⟨u,v,hu⟩ := h.atThree (by simpa using ‹¬(D == 10) = true›)
      rw [minor_eq] at hu
      exact seen_of (by decide) hu
  · by_cases hd : D = 3
    · simp [hd]
    obtain ⟨u,v,hu⟩ := h.atFive hd
    rw [minor_eq] at hu
    rcases hu with h|h <;> simp [seen_of (by decide) h]

end Octahedral.Mordell
