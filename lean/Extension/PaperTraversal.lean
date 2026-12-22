import PaperLocal
import DirectDigit
import DirectTraversal

/-! The shift filter and the second traversal as rational congruences.
The mask equivalence concerns sets of states and arithmetic tests.
Search, scheduling and the representation of those sets in C are external. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace Octahedral.Paper
open Direct

/-- A denominator v times m, with v prime to p and m = p^b. -/
theorem local_division {p v a m : ℤ} {b : ℕ} {x : ℚ}
    (cp : IsCoprime v p) (nv : v ≠ 0) (hm : m = p^b) (nm : m ≠ 0)
    (hx : (v:ℚ)*m*x = a) (i : ℕ) (u : ℤ) :
    LocalClass p i x u ↔ a ≡ v*m*u [ZMOD m*p^i] := by
  rw [Int.modEq_comm,Int.modEq_iff_dvd]
  constructor
  · rintro ⟨w,r,cw,_,hr⟩
    have cg : IsCoprime (m*p^i) w := by rw [hm,← pow_add]; exact cw.symm.pow_left
    apply cg.dvd_of_dvd_mul_left
    refine ⟨v*r,?_⟩
    apply Int.cast_injective (α:=ℚ)
    push_cast
    linear_combination (v:ℚ) * m * hr - (w:ℚ) * hx
  · rintro ⟨r,hr⟩
    refine ⟨v,r,cp,nv,?_⟩
    apply mul_left_cancel₀ (Int.cast_ne_zero.mpr nm : (m : ℚ) ≠ 0)
    have hs := congrArg (fun t : ℤ => (t:ℚ)) hr
    push_cast at hs
    linear_combination hx + hs

theorem odd_three {v : ℤ} (cv : IsCoprime v 3) (nv : v ≠ 0)
    (U D j L G H u : ℤ) (b i : ℕ) :
    LocalClass 3 i (oddValue U D (3^b) j v L G H / 3^b) u ↔
      num U D (3^b) j v L G H ≡ 12*v^2*3^b*u [ZMOD 3^(b+1+i)] := by
  have cp : IsCoprime (4*v^2) 3 :=
    IsCoprime.mul_left (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) cv.pow_left
  rw [pow_add, show 12*v^2*3^b = (4:ℤ)*v^2*3^(b+1) by rw [pow_succ]; ring]
  apply local_division cp (by positivity) rfl (by positivity)
  rw [← odd_integer_num nv]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem odd_five {v : ℤ} (cv : IsCoprime v 5) (nv : v ≠ 0)
    (U D j L G H u : ℤ) (b i : ℕ) :
    LocalClass 5 i (oddValue U D (3^b) j v L G H / 3^b) u ↔
      num U D (3^b) j v L G H ≡ 12*v^2*3^b*u [ZMOD 5^i] := by
  have a : IsCoprime (12:ℤ) 5 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  have c : IsCoprime (3:ℤ) 5 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  apply local_class_iff ((a.mul_left cv.pow_left).mul_left c.pow_left) (by positivity)
  rw [← odd_integer_num nv]
  push_cast
  field_simp

/-- The root condition in (6.9) is equivalent to the divisibility
test (6.7) on T for every positive b. -/
theorem odd_filter (b d : ℕ) (U D j L G H : ℤ) (hb : 0 < b) :
    LocalClass 3 b (oddValue U D (3^b) j (2^d) L G H) 0 ↔
      ∃ ρ : ℤ, j ≡ 2^d*ρ + 2*U*3^b [ZMOD 3^(b+1)] ∧
        3^(b+1) ∣ Cover.phi L G H ρ := by
  have cv : IsCoprime ((2:ℤ)^d) 3 :=
    IsCoprime.pow_left (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
  have cp : IsCoprime (4*((2:ℤ)^d)^2) 3 :=
    IsCoprime.mul_left (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) cv.pow_left
  rw [← shift_filter b d U D j L G H hb]
  have eq : ((4*((2:ℤ)^d)^2 : ℤ) : ℚ) * ((3:ℤ) : ℚ) *
      oddValue U D (3^b) j (2^d) L G H = (num U D (3^b) j (2^d) L G H : ℚ) := by
    rw [← odd_integer_num (by positivity)]
    push_cast
    ring
  rw [local_division cp (by positivity) (b:=1) (by decide) (by decide) eq,
    mul_zero,Int.modEq_zero_iff_dvd,pow_succ']

/-- The rational change formula in (7.3), without assuming k > 0
or q divisible by 3. -/
theorem odd_change {v j U q r e : ℤ} (cv : IsCoprime v 3) (nv : v ≠ 0)
    (D L G H l g h : ℤ) (k : ℕ)
    (hj : j ≡ v*r [ZMOD 3]) (hw : 2*U*q ≡ v*e [ZMOD 3]) :
    let T := oddValue U D q j v L G H
    let T' := oddValue U D q j v (L+3^k*l) (G+3^k*g) (H+3^k*h)
    LocalClass 3 (k+1) (T'-T-3^k*((v:ℚ)/4)*delta r e H (3^k) l g h) 0 := by
  intro T T'
  let η := delta r e H (3^k) l g h
  let a := num U D q j v (L+3^k*l) (G+3^k*g) (H+3^k*h) -
    (num U D q j v L G H + 3^(k+1)*(v^3*η))
  have cp : IsCoprime (4*v^2) 3 :=
    IsCoprime.mul_left (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) cv.pow_left
  have eq : ((4*v^2:ℤ) : ℚ) * ((3:ℤ) : ℚ) * (T'-T-3^k*((v:ℚ)/4)*η) = (a:ℚ) := by
    unfold a T T'
    rw [Int.cast_sub,Int.cast_add,← odd_integer_num nv,← odd_integer_num nv]
    push_cast
    ring
  rw [local_division cp (by positivity) (b:=1) (by decide) (by decide) eq,
    mul_zero,Int.modEq_zero_iff_dvd,← pow_succ']
  exact (change_digit D L G H l g h k hj hw).symm.dvd

abbrev Pair3 := Fin 3 × Fin 3
abbrev Child3 := Fin 3 × Fin 3 × Fin 3
abbrev FiveState := Fin 5 × Fin 2 × Fin 5

theorem sizes : Fintype.card Pair3 = 9 ∧ Fintype.card Child3 = 27 ∧
    Fintype.card FiveState = 50 := by
  simp [Pair3,Child3,FiveState]

/-- Candidate at a node of depth k. Include newly available b = k+1. -/
structure Trial (k : ℕ) where
  U : ℤ
  D : ℤ
  j : ℤ
  d : ℕ
  b : ℕ
  avail : b ≤ k+1
  key : Pair3
  first : j ≡ 2^d*key.1.val [ZMOD 3]
  second : 2*U*3^b ≡ 2^d*key.2.val [ZMOD 3]

def childDelta (H : ℤ) (k : ℕ) (a : Pair3) (c : Child3) : ℤ :=
  delta a.1.val a.2.val H (3^k) c.1.val c.2.1.val c.2.2.val

def nextDigit (H : ℤ) (k : ℕ) (a : Pair3) (c : Child3) : Fin 3 :=
  ⟨(childDelta H k a c % 3).toNat, by omega⟩

theorem next_residue (H : ℤ) (k : ℕ) (a : Pair3) (c : Child3) :
    childDelta H k a c ≡ ((nextDigit H k a c).val:ℤ) [ZMOD 3] := by
  unfold nextDigit
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (3:ℤ) ≠ 0))]
  exact (Int.mod_modEq ..).symm

theorem key_residue (j : ℤ) (d : ℕ) :
    ∃! r : Fin 3, j ≡ 2^d*r.val [ZMOD 3] := by
  have cp : IsCoprime (3:ℤ) (2^d) :=
    IsCoprime.pow_right (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
  obtain ⟨a,b,he⟩ := cp
  let r : Fin 3 := ⟨(b*j%3).toNat,by omega⟩
  have hr : b*j ≡ (r.val:ℤ) [ZMOD 3] := by
    unfold r
    simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (3:ℤ) ≠ 0))]
    exact (Int.mod_modEq ..).symm
  have hj : j ≡ 2^d*r.val [ZMOD 3] := by
    refine Int.ModEq.trans ?_ (hr.mul_left (2^d))
    refine Int.modEq_iff_dvd.mpr ⟨-a*j,?_⟩
    linear_combination j*he
  refine ⟨r,hj,?_⟩
  intro x hx
  have m := (hx.symm.trans hj).dvd
  rw [← mul_sub] at m
  have := (show IsCoprime (3:ℤ) (2^d) from ⟨a,b,he⟩).dvd_of_dvd_mul_left m
  omega

def childTest {k : ℕ} (t : Trial k) (L G H u : ℤ) (c : Child3) : Prop :=
  LocalClass 3 (k+1-t.b)
    (oddValue t.U t.D (3^t.b) t.j (2^t.d)
      (L+3^k*c.1.val) (G+3^k*c.2.1.val) (H+3^k*c.2.2.val) / 3^t.b) u

def groupedTest {k : ℕ} (t : Trial k) (L G H u : ℤ) (z : Fin 3) : Prop :=
  num t.U t.D (3^t.b) t.j (2^t.d) L G H + 3^(k+1)*((2^t.d)^3*z.val) ≡
    12*(2^t.d)^2*3^t.b*u [ZMOD 3^(k+2)]

theorem grouped_iff {k : ℕ} (t : Trial k) (L G H u : ℤ) (c : Child3) :
    childTest t L G H u c ↔ groupedTest t L G H u (nextDigit H k t.key c) := by
  unfold childTest groupedTest
  have cp : IsCoprime ((2:ℤ)^t.d) 3 :=
    IsCoprime.pow_left (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
  have e : t.b+1+(k+1-t.b) = k+2 := by have := t.avail; omega
  have a := odd_three cp (by positivity) t.U t.D t.j
    (L+3^k*c.1.val) (G+3^k*c.2.1.val) (H+3^k*c.2.2.val) u t.b (k+1-t.b)
  rw [e] at a
  push_cast at a
  rw [a]
  have ch := change_digit t.D L G H c.1.val c.2.1.val c.2.2.val k t.first t.second
  have z := (next_residue H k t.key c).mul_left (((2:ℤ)^t.d)^3)
  have z' := Int.ModEq.mul_left' (c:=(3:ℤ)^(k+1)) z
  rw [← pow_succ] at z'
  have bridge := ch.trans (z'.add_left _)
  exact ⟨bridge.symm.trans, bridge.trans⟩

/-- Each pair of residues has a mask for each of its three changes.
The predicate can require a common substitution, the two other
prime tests, geometry and any restrictions from earlier levels. -/
def mask {k : ℕ} (allow : Trial k → ℤ → FiveState → Prop) (L G H : ℤ)
    (a : Pair3) (z : Fin 3) (s : FiveState) : Prop :=
  ∃ (t : Trial k) (u : ℤ), allow t u s ∧ t.key = a ∧ groupedTest t L G H u z

/-- A state in all three masks of any one pair can be removed before
the 27 children are examined. Other states use the nine actual digits
of each child. The witnesses may depend on the child. -/
theorem grouped_children {k : ℕ} (allow : Trial k → ℤ → FiveState → Prop)
    (L G H : ℤ) (s : FiveState) :
    (∀ c : Child3, ∃ (t : Trial k) (u : ℤ), allow t u s ∧ childTest t L G H u c) ↔
      (∃ a, ∀ z, mask allow L G H a z s) ∨
      (∀ c : Child3, ∃ a, mask allow L G H a (nextDigit H k a c) s) := by
  constructor
  · intro h
    right
    intro c
    obtain ⟨t,u,ht,test⟩ := h c
    exact ⟨t.key,t,u,ht,rfl,(grouped_iff t L G H u c).mp test⟩
  · intro h c
    obtain ⟨a,t,u,ht,rfl,test⟩ : ∃ a, mask allow L G H a (nextDigit H k a c) s := by
      rcases h with ⟨a,h⟩ | h
      · exact ⟨a,h _⟩
      · exact h c
    exact ⟨t,u,ht,(grouped_iff t L G H u c).mpr test⟩

/-- For b = k+1 the passing digit is unique and the tested precision
of the quotient is zero. The old-node divisibility hypothesis is the
preliminary test in Section 7. -/
theorem new_candidate {k : ℕ} (t : Trial k) (L G H : ℤ)
    (hb : t.b = k+1)
    (ht : 3^(k+1) ∣ num t.U t.D (3^t.b) t.j (2^t.d) L G H) :
    ∃! z : Fin 3, ∀ u : ℤ, groupedTest t L G H u z := by
  have cp : IsCoprime (3:ℤ) (2^t.d) :=
    IsCoprime.pow_right (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
  obtain ⟨z,⟨lo,hi,hd⟩,uniq⟩ := required_digit (by positivity) ht cp
  let w : Fin 3 := ⟨z.toNat, by omega⟩
  have hw : (w.val:ℤ) = z := Int.toNat_of_nonneg lo
  refine ⟨w,?_,?_⟩
  · intro u
    unfold groupedTest
    rw [hw,pow_succ _ (k+1)]
    refine (Int.modEq_zero_iff_dvd.mpr hd).trans (Int.modEq_zero_iff_dvd.mpr ?_).symm
    refine ⟨4*(2^t.d)^2*u,?_⟩
    rw [hb]
    ring
  · intro y hy
    have hy' := hy 0
    unfold groupedTest at hy'
    rw [mul_zero,Int.modEq_zero_iff_dvd,pow_succ _ (k+1)] at hy'
    have eq := uniq y.val ⟨by omega,by omega,hy'⟩
    omega

end Octahedral.Paper
