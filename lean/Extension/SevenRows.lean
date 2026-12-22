import SevenMarkers
import SmallFactors

/-!
For d = gcd(n,42), decompose d=s r. Each admissible row of the
residue table for n/d modulo 168 specifies k and the prime class u.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
namespace Octahedral.Seven

open Transfer Mordell

def parts : List ℕ := [1,2,3,6,7,14,21,42]

def okRow (d i : ℕ) : Bool :=
  decide (i%2 = 1 ∧ i%3 ≠ 0 ∧ i%7 ≠ 0 ∧
    (d%3 ≠ 0 ∨ d*i%9 = 3) ∧
    (d%7 ≠ 0 ∨ d*i%49 = 21 ∨ d*i%49 = 35 ∨ d*i%49 = 42) ∧
    d*i%8 ≠ 3)

structure Proposal where
  k : ℕ
  s : ℕ
  r : ℕ
  l : ℕ
  u : ℕ

def validRow (d i : ℕ) (v : Proposal) : Bool :=
  let ⟨k,s,r,l,u⟩ := v
  decide (s*r = d ∧ s*l = 21 ∧ 0 < s ∧ 0 < l ∧
    (k=1 ∨ k=2 ∧ r=1) ∧ (r = 1 ∨ r = 2 ∧ (k*s)%2 = 1) ∧
    i%2 = 1 ∧ u%2 = 1 ∧ i.Coprime 168 ∧ u.Coprime 168 ∧
    4*(k*s) ∣ 168 ∧ 4*(l*r) ∣ 168) &&
  residueTest 3 k s r l i u && residueTest 7 k s r l i u &&
  decide (symbol (k*s) r l i u = 1)

def propose : ℕ → List Proposal
  | 1 => [⟨1,1,1,21,1⟩,⟨2,1,1,21,11⟩]
  | 2 => [⟨1,1,2,21,1⟩,⟨1,1,2,21,37⟩]
  | 3 => [⟨2,3,1,7,5⟩,⟨1,3,1,7,19⟩]
  | 6 => [⟨1,3,2,7,17⟩]
  | 7 => [⟨2,7,1,3,5⟩,⟨1,7,1,3,19⟩]
  | 14 => [⟨1,7,2,3,13⟩]
  | 21 => [⟨1,21,1,1,1⟩,⟨2,21,1,1,1⟩]
  | 42 => [⟨1,21,2,1,1⟩,⟨1,21,2,1,5⟩]
  | _ => []

def checkedRow (d : ℕ) : Bool :=
  (List.range 168).all (fun i => !(okRow d i) || (propose d).any (validRow d i))

private theorem row1 : checkedRow 1 = true := by decide +kernel
private theorem row2 : checkedRow 2 = true := by decide +kernel
private theorem row3 : checkedRow 3 = true := by decide +kernel
private theorem row6 : checkedRow 6 = true := by decide +kernel
private theorem row7 : checkedRow 7 = true := by decide +kernel
private theorem row14 : checkedRow 14 = true := by decide +kernel
private theorem row21 : checkedRow 21 = true := by decide +kernel
private theorem row42 : checkedRow 42 = true := by decide +kernel

theorem checked : parts.all checkedRow = true := by
  simp only [parts,List.all_cons,List.all_nil,row1,row2,row3,row6,row7,row14,row21,row42,
    Bool.true_and]

def Unscaled (n : ℕ) :=
  n%4 ≠ 0 ∧ n%8 ≠ 3 ∧ (n%3 ≠ 0 ∨ n%9 = 3) ∧
    (n%7 ≠ 0 ∨ n%49 = 21 ∨ n%49 = 35 ∨ n%49 = 42)

theorem find_row {n : ℕ} (h : Unscaled n) :
    ∃ d t v, n = d*t ∧ validRow d (t%168) v = true := by
  generalize hg : Nat.gcd n 42 = d
  obtain ⟨t,rfl⟩ : d ∣ n := hg ▸ Nat.gcd_dvd_left _ _
  have he : d ∣ 42 := hg ▸ Nat.gcd_dvd_right _ _
  have hmem : d ∈ parts := by
    have hle := Nat.le_of_dvd (by decide) he
    have test : ∀ i : Fin 43, i.val ∣ 42 → i.val ∈ parts := by decide +kernel
    exact test ⟨d,by omega⟩ he
  obtain ⟨h4,h8,h3,h7⟩ := h
  have h2 := unit_of_part (q:=2) (by decide) (by decide : 2 ∣ 168) hg h4
  have hr : okRow d (t%168) = true := by
    unfold okRow
    rw [decide_eq_true_eq]
    refine ⟨by omega,unit_of_part (by decide) (by decide) hg (by omega),
      unit_of_part (by decide) (by decide) hg (by omega),?_,?_,?_⟩
    · by_cases hd : d%3 = 0
      · have hz : d*t%3 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hd) _)
        have eq : d*(t%168)%9 = d*t%9 := part_value t hd (by decide)
        omega
      exact .inl hd
    · by_cases hd : d%7 = 0
      · have hz : d*t%7 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hd) _)
        have eq : d*(t%168)%49 = d*t%49 := part_value t hd (by decide)
        omega
      exact .inl hd
    · have eq : d*(t%168)%8 = d*t%8 := ((Nat.mod_modEq t 168).of_dvd (by decide)).mul_left d
      exact eq.symm ▸ h8
  have row := List.all_eq_true.mp checked d hmem
  have ok := List.all_eq_true.mp row (t%168) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [hr,Bool.not_true,Bool.false_or,List.any_eq_true] at ok
  obtain ⟨v,_,hv⟩ := ok
  exact ⟨d,t,v,rfl,hv⟩

end Octahedral.Seven
