import Init

/-!
Table 4, Section 9. This calculation is independent of the parameter
searches and the reduction proofs. It checks the sizes of the domains
*before* the minor tests. All ranges begin at zero unless specified.
-/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
namespace Octahedral.PaperCounts

/-- On the four determinants this is the product of the distinct
primes dividing the period 8Δ. -/
def radical (Δ : Nat) := if Δ % 2 = 0 then Δ else 2*Δ

/-- An unbounded version of the divisor condition in the paper. -/
def SquarefreeDivisor (Δ d : Nat) : Prop :=
  0 < d ∧ d ∣ 8*Δ ∧ ∀ e : Nat, e*e ∣ d → e ≤ 1

abbrev Bounds (Δ d : Nat) : Prop :=
  d ≤ radical Δ ∧ 0 < d ∧ d ∣ radical Δ

abbrev BoundedDivisor (Δ d : Nat) : Prop :=
  0 < d ∧ d ∣ 8*Δ ∧ ∀ e ∈ List.range (d+1), e*e ∣ d → e ≤ 1

theorem checked_divisors (Δ : Nat) (hd : Δ = 3 ∨ Δ = 10 ∨ Δ = 30 ∨ Δ = 21) :
    radical Δ ≤ 8*Δ ∧
    ∀ d ∈ List.range (8*Δ+1), Bounds Δ d ↔ BoundedDivisor Δ d := by
  rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel
  done

theorem squarefree_iff (Δ d : Nat) (hd : Δ = 3 ∨ Δ = 10 ∨ Δ = 30 ∨ Δ = 21) :
    Bounds Δ d ↔ SquarefreeDivisor Δ d := by
  obtain ⟨limit,test⟩ := checked_divisors Δ hd
  constructor
  · intro h
    have bound := Nat.le_trans h.1 limit
    obtain ⟨pos,dv,sf⟩ := (test d (List.mem_range.mpr (Nat.lt_succ_of_le bound))).mp h
    refine ⟨pos,dv,?_⟩
    intro e he
    have hle := Nat.le_of_dvd pos (Nat.dvd_trans (Nat.dvd_mul_right e e) he)
    exact sf e (List.mem_range.mpr (Nat.lt_succ_of_le hle)) he
  · rintro ⟨pos,dv,sf⟩
    have hle := Nat.le_of_dvd (show 0 < 8*Δ by omega) dv
    apply (test d (List.mem_range.mpr (Nat.lt_succ_of_le hle))).mpr
    exact ⟨pos,dv,fun e _ => sf e⟩
  done

/-- Congruence restrictions after square descent, at n = d i.
At the odd primes dividing Δ, a test is needed only when p divides d. -/
abbrev Allowed (Δ d i : Nat) : Prop :=
  (Δ = 21 → d*i % 8 ≠ 3) ∧
  (Δ = 30 → d*i % 16 ≠ 2) ∧
  (3 ∣ Δ → 3 ∣ d → d*i % 9 = 3) ∧
  (Δ = 10 → 5 ∣ d → d*i % 25 = 5 ∨ d*i % 25 = 20) ∧
  (Δ = 30 → 5 ∣ d → d*i % 25 = 10 ∨ d*i % 25 = 15) ∧
  (Δ = 21 → 7 ∣ d → d*i % 49 = 21 ∨ d*i % 49 = 35 ∨ d*i % 49 = 42)

def pairs (Δ : Nat) : List (Nat × Nat) :=
  let ds := (List.range (radical Δ+1)).filter fun d => decide (0 < d ∧ d ∣ radical Δ)
  let units := (List.range (8*Δ)).filter fun i => decide (Nat.gcd i (8*Δ) = 1)
  (ds.flatMap fun d => units.map fun i => (d,i)).filter fun x =>
    decide (Allowed Δ x.1 x.2)

theorem mem_pairs (Δ d i : Nat) :
    (d,i) ∈ pairs Δ ↔
      ((d ≤ radical Δ ∧ (0 < d ∧ d ∣ radical Δ)) ∧
       i < 8*Δ ∧ Nat.gcd i (8*Δ) = 1) ∧ Allowed Δ d i := by
  simp only [pairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    Nat.lt_succ_iff, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_, ha, _, hb, rfl, rfl⟩, h⟩
    exact ⟨⟨ha, hb⟩, h⟩
  · rintro ⟨⟨ha, hb⟩, h⟩
    exact ⟨⟨d, ha, i, hb, rfl, rfl⟩, h⟩
  done

theorem pair_criterion (Δ d i : Nat) (hd : Δ = 3 ∨ Δ = 10 ∨ Δ = 30 ∨ Δ = 21) :
    (d,i) ∈ pairs Δ ↔ SquarefreeDivisor Δ d ∧ i < 8*Δ ∧
      Nat.gcd i (8*Δ) = 1 ∧ Allowed Δ d i := by
  rw [mem_pairs, ← squarefree_iff Δ d hd]
  simp only [Bounds, and_assoc]
  done

theorem pairs_3 : (pairs 3).Nodup ∧ (pairs 3).length = 24 := by
  decide +kernel
  done

theorem pairs_10 : (pairs 10).Nodup ∧ (pairs 10).length = 96 := by
  decide +kernel
  done

theorem pairs_30 : (pairs 30).Nodup ∧ (pairs 30).length = 252 := by
  decide +kernel
  done

theorem pairs_21 : (pairs 21).Nodup ∧ (pairs 21).length = 189 := by
  decide +kernel
  done

structure Matrix where
  (a b c f g : Nat)
  (h : Int)
  deriving DecidableEq

def det (m : Matrix) : Int :=
  let a : Int := m.a
  let b : Int := m.b
  let c : Int := m.c
  let f : Int := m.f
  let g : Int := m.g
  let h := m.h
  a*b*c + 2*f*g*h - a*f*f - b*g*g - c*h*h

def between (lo hi : Nat) : List Nat :=
  (List.range (hi+1)).filter fun x => decide (lo ≤ x)

theorem mem_between (x lo hi : Nat) :
    x ∈ between lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  simp only [between, List.mem_filter, List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq, and_comm]
  done

def signed (n : Nat) : List Int :=
  (List.range (2*n+1)).map fun (j : Nat) => (j : Int) - n

theorem mem_signed (h : Int) (n : Nat) :
    h ∈ signed n ↔ -(n : Int) ≤ h ∧ h ≤ n := by
  simp only [signed, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    omega
  · intro hh
    exact ⟨(h+n).toNat, by omega, by omega⟩
  done

/-- a,b,c are diagonal entries. The off-diagonal entries are
f in position (2,3), g in position (1,3), and h in position (1,2). -/
def matrices (Δ : Nat) : List Matrix :=
  let boxes :=
    (between 1 4).flatMap fun a =>
    (between a 10).flatMap fun b =>
    (between b (4*Δ/(a*b))).flatMap fun c =>
    (List.range (b/2+1)).flatMap fun f =>
    (List.range (a/2+1)).flatMap fun g =>
    (signed (a/2)).map fun h => Matrix.mk a b c f g h
  boxes.filter fun m => decide
    (2*((m.f : Int)+m.g-m.h) ≤ (m.a : Int)+m.b ∧ det m = Δ)

def Reduced (Δ : Nat) (m : Matrix) : Prop :=
  1 ≤ m.a ∧ m.a ≤ 4 ∧ m.a ≤ m.b ∧ m.b ≤ 10 ∧ m.b ≤ m.c ∧
  m.a*m.b*m.c ≤ 4*Δ ∧ 2*m.f ≤ m.b ∧ 2*m.g ≤ m.a ∧
  -(m.a : Int) ≤ 2*m.h ∧ 2*m.h ≤ m.a ∧
  2*((m.f : Int)+m.g-m.h) ≤ (m.a : Int)+m.b ∧ det m = Δ

theorem mem_matrices (m : Matrix) (Δ : Nat) :
    m ∈ matrices Δ ↔ Reduced Δ m := by
  obtain ⟨a,b,c,f,g,h⟩ := m
  simp only [matrices, Reduced, List.mem_filter, decide_eq_true_eq,
    List.mem_flatMap, List.mem_map, mem_between, List.mem_range, Nat.lt_succ_iff,
    mem_signed, Matrix.mk.injEq]
  constructor
  · rintro ⟨⟨A,ha,B,hb,C,hc,F,hf,G,hg,H,hh,rfl,rfl,rfl,rfl,rfl,rfl⟩,hlt⟩
    have hab : 0 < A*B := Nat.mul_pos ha.1 (Nat.le_trans ha.1 hb.1)
    have hprod := (Nat.le_div_iff_mul_le hab).mp hc.2
    rw [Nat.mul_comm C] at hprod
    exact ⟨ha.1,ha.2,hb.1,hb.2,hc.1,hprod,by omega,by omega,by omega,by omega,hlt⟩
  · rintro ⟨ha,ha',hab,hb,hbc,hprod,hf,hg,h₁,h₂,hlt⟩
    have hp : 0 < a*b := Nat.mul_pos ha (Nat.le_trans ha hab)
    rw [Nat.mul_comm (a*b)] at hprod
    have hc := (Nat.le_div_iff_mul_le hp).mpr hprod
    exact ⟨⟨a,⟨ha,ha'⟩,b,⟨hab,hb⟩,c,⟨hbc,hc⟩,f,by omega,g,by omega,h,
      ⟨by omega,by omega⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩,hlt⟩
  done

theorem matrices_3 : (matrices 3).Nodup ∧ (matrices 3).length = 2 := by
  decide +kernel
  done

theorem matrices_10 : (matrices 10).Nodup ∧ (matrices 10).length = 9 := by
  decide +kernel
  done

theorem matrices_30 : (matrices 30).Nodup ∧ (matrices 30).length = 13 := by
  decide +kernel
  done

theorem matrices_21 : (matrices 21).Nodup ∧ (matrices 21).length = 12 := by
  decide +kernel
  done

end Octahedral.PaperCounts

#print axioms Octahedral.PaperCounts.checked_divisors
#print axioms Octahedral.PaperCounts.squarefree_iff
#print axioms Octahedral.PaperCounts.mem_pairs
#print axioms Octahedral.PaperCounts.pair_criterion
#print axioms Octahedral.PaperCounts.pairs_3
#print axioms Octahedral.PaperCounts.pairs_10
#print axioms Octahedral.PaperCounts.pairs_30
#print axioms Octahedral.PaperCounts.pairs_21
#print axioms Octahedral.PaperCounts.mem_between
#print axioms Octahedral.PaperCounts.mem_signed
#print axioms Octahedral.PaperCounts.mem_matrices
#print axioms Octahedral.PaperCounts.matrices_3
#print axioms Octahedral.PaperCounts.matrices_10
#print axioms Octahedral.PaperCounts.matrices_30
#print axioms Octahedral.PaperCounts.matrices_21
