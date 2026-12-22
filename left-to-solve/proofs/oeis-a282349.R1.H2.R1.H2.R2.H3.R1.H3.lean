import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1

-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H3
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Adapted from my work on Pollock's octahedral conjecture (CoverLocal and CoverBands).
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture
-- A single shift and form work at the three primes simultaneously.

namespace PollockBands

/-- One linear correction when the derivative is a unit. -/
theorem adjust {p D u m a : ℕ} (hp : Nat.Prime p) (ha : ¬ p ∣ a) (h : u ≡ m [MOD D]) :
    ∃ t : ℕ, u + D * (a * t) ≡ m [MOD D*p] := by
  let : Fact p.Prime := ⟨hp⟩
  let v : ZMod p := (↑(m / D) - ↑(u / D) : ZMod p) / a
  have hna : (a : ZMod p) ≠ 0 := by
    simpa only [Ne, ZMod.natCast_eq_zero_iff] using ha
  have hd : u / D + a * v.val ≡ m / D [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    dsimp [v]
    rw [mul_div_cancel₀ _ hna, add_sub_cancel]
  refine ⟨v.val,?_⟩
  have hh := (hd.mul_left' D).add_left (u % D)
  rw [mul_add, ← add_assoc, Nat.mod_add_div] at hh
  rwa [show u % D = m % D from h, Nat.mod_add_div] at hh

def eps (p : ℕ) := if p = 2 then 3 else 1

/-- Lift a single square term. At two the change to the variable uses
one fewer power of the prime than the change to its square. -/
theorem step_square {p k z m a x : ℕ} (hp : Nat.Prime p) (hk : eps p ≤ k)
    (ha : ¬ p ∣ a) (hx : ¬ p ∣ x) (h : z+a*x^2 ≡ m [MOD p^k]) :
    ∃ y : ℕ, (¬ p ∣ y) ∧ z+a*y^2 ≡ m [MOD p^(k+1)] := by
  have choice : ∃ r b : ℕ, p ∣ r ∧ p^(k+1) ∣ r^2 ∧ 2*r = p^k*b ∧ ¬ p ∣ b := by
    by_cases h2 : p = 2
    · subst p
      have h3 : 3 ≤ k := hk
      refine ⟨2^(k-1),1,dvd_pow_self _ (by omega),?_,?_,by decide⟩
      · rw [← pow_mul]
        exact pow_dvd_pow _ (by omega)
      · rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
    · have h1 : 1 ≤ k := by simpa [eps,h2] using hk
      refine ⟨p^k,2,dvd_pow_self _ (by omega),?_,mul_comm ..,?_⟩
      · rw [← pow_mul]
        exact pow_dvd_pow _ (by omega)
      · intro he
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he)
  obtain ⟨r,b,hr,hr2,hb,hu⟩ := choice
  have hax : ¬p ∣ b*(a*x) := by
    rw [hp.dvd_mul, hp.dvd_mul]
    exact fun he => he.elim hu (fun hh => hh.elim ha hx)
  obtain ⟨t,ht⟩ := adjust hp hax h
  refine ⟨x+r*t,?_,?_⟩
  · intro h'
    exact hx ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hr t)).mpr h')
  · rw [pow_succ] at hr2 ⊢
    rw [show z+a*(x+r*t)^2 = z+a*x^2+(2*r)*(a*x*t)+r^2*(a*t^2) by ring, hb,
        show p^k*b*(a*x*t) = p^k*(b*(a*x)*t) by ring]
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hr2 _)).trans ht

/-- A square root modulo the small initial power lifts to any precision
when the starting root and multiplier are both units. -/
theorem square_lift {p z m a : ℕ} (hp : Nat.Prime p) (ha : ¬ p ∣ a)
    (h : z+a ≡ m [MOD p^eps p]) (n : ℕ) :
    ∃ y : ℕ, z+a*y^2 ≡ m [MOD p^n] := by
  have aux (k : ℕ) : ∃ x : ℕ, (¬p ∣ x) ∧ z+a*x^2 ≡ m [MOD p^(eps p + k)] := by
    induction k with
    | zero =>
      refine ⟨1,hp.not_dvd_one,?_⟩
      simpa only [one_pow, mul_one, Nat.add_zero] using h
    | succ k ih =>
      obtain ⟨x,hx,he⟩ := ih
      exact step_square hp (Nat.le_add_right _ _) ha hx he
  obtain ⟨x,_,hx⟩ := aux n
  exact ⟨x,hx.of_dvd (pow_dvd_pow p (Nat.le_add_left n _))⟩

/-- A ternary diagonal congruence. -/
def HasMod (A B C m d : ℕ) : Prop :=
  ∃ x y z : ℕ, A*x^2+B*y^2+C*z^2 ≡ m [MOD d]

open Polynomial in
/-- At an odd prime where all the coefficients are units, use two
quadratics over the residue field and the third variable to lift. -/
theorem good_prime {A B C p : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2)
    (ha : ¬p ∣ A) (hb : ¬p ∣ B) (hc : ¬p ∣ C) (m n : ℕ) :
    HasMod A B C m (p^n) := by
  let : Fact p.Prime := ⟨hp⟩
  have aa : (A : ZMod p) ≠ 0 := by simpa only [Ne, ZMod.natCast_eq_zero_iff] using ha
  have bb : (B : ZMod p) ≠ 0 := by simpa only [Ne, ZMod.natCast_eq_zero_iff] using hb
  let f := Polynomial.C (A : ZMod p) * X^2
  let g := Polynomial.C (B : ZMod p) * X^2 - Polynomial.C ((m:ZMod p)-C)
  have hf : f.degree = 2 := degree_C_mul_X_pow 2 aa
  have hg : g.degree = 2 := by
    unfold g
    rw [degree_sub_C, degree_C_mul_X_pow 2 bb]
    · rfl
    rw [degree_C_mul_X_pow 2 bb]
    decide
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    exact hp.eq_two_or_odd.resolve_left h2
  obtain ⟨x,y,he⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  have hval : A*x.val^2+B*y.val^2+C ≡ m [MOD p^eps p] := by
    rw [show eps p = 1 by simp [eps,h2],pow_one]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val]
    simp only [f,g,eval_sub,eval_C,eval_mul,eval_pow,eval_X] at he
    rw [← add_sub_assoc, sub_eq_zero] at he
    exact (eq_sub_iff_add_eq.mp he)
  obtain ⟨z,hz⟩ := square_lift hp hc hval n
  exact ⟨x.val,y.val,z,hz⟩

/-- Lift a prescribed low part of the quotient, also for a negative
difference. No division by a nonunit in a residue ring is needed. -/
theorem quotient {a b d u : ℕ} (h : a ≡ b + d*u [MOD d*8]) :
    ∃ r : ℕ, r < 311040 ∧ r ≡ u [MOD 8] ∧ a ≡ b+d*r [MOD d*311040] := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp (Int.natCast_modEq_iff.mpr h.symm)
  push_cast at ht
  let r := ((u + 8*t) % 311040).toNat
  have hr : (r : ℤ) ≡ u + 8*t [ZMOD 311040] := by
    unfold r
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    exact Int.mod_modEq _ _
  refine ⟨r, by unfold r; omega, ?_, ?_⟩
  · apply Int.natCast_modEq_iff.mp
    exact (hr.of_dvd (by decide : (8 : ℤ) ∣ 311040)).trans (by
      unfold Int.ModEq
      omega)
  · apply Int.natCast_modEq_iff.mp
    push_cast
    rw [ht, show (b : ℤ) + d*u + d*8*t = b+d*(u+8*t) by ring]
    exact (hr.symm.mul_left' (c := (d : ℤ))).add_left b

theorem bounded {i t m : ℕ} (ht : t < m) (h : HasMod 1 1 i t m) :
    ∃ U V W : ℕ, U < m ∧ V < m ∧ W < m ∧ (1*(1*U^2+1*V^2+i*W^2))%m=t := by
  have hm : 0 < m := by omega
  obtain ⟨x,y,z,h⟩ := h
  refine ⟨x%m,y%m,z%m,Nat.mod_lt _ hm,Nat.mod_lt _ hm,Nat.mod_lt _ hm,?_⟩
  rw [one_mul]
  have l := ((((Nat.mod_modEq x m).pow 2).mul_left 1).add
    (((Nat.mod_modEq y m).pow 2).mul_left 1)).add (((Nat.mod_modEq z m).pow 2).mul_left i)
  exact Eq.trans (show _ % m = t % m from l.trans h) (Nat.mod_eq_of_lt ht)

theorem binary {i t v w : ℕ} (h : t ≡ 1 + v^2 + i*w^2 [MOD 8]) (n : ℕ) :
    HasMod 1 1 i t (2^n) := by
  have low : v^2+i*w^2+1 ≡ t [MOD 2^eps 2] := by
    rw [show v^2+i*w^2+1=1+v^2+i*w^2 by ring]
    exact h.symm
  obtain ⟨x,hx⟩ := square_lift Nat.prime_two (by decide : ¬ 2 ∣ 1) low n
  exact ⟨x,v,w,by rw [show 1*x^2+1*v^2+i*w^2=v^2+i*w^2+1*x^2 by ring]; exact hx⟩

/-- After removing the common power of two, these are the two sides
of the congruence, before the last term 12r. Here v*w = 2^25. -/
def left (j w S X : ℕ) := j*(6*X^2+1) + 2*j^3*w^2*S^2
def right (i j v w S X E : ℕ) :=
  24*v*E + 6*X*j^2*w*S + 4*(2+i^3)*w^2*S^2 + 2*(2+i)

theorem cube_three (x : ℕ) : x^3 ≡ x [MOD 3] := by
  have aux : ∀ u : Fin 3, u.val^3 ≡ u.val [MOD 3] := by decide
  have h := Nat.mod_modEq x 3
  exact (h.pow 3).symm.trans ((aux ⟨_,Nat.mod_lt x (by decide)⟩).trans h)

theorem unit_three (x : ℕ) (h : x%3 ≠ 0) : x^2 ≡ 1 [MOD 3] := by
  have hx := (Nat.mod_modEq x 3).pow 2
  apply hx.symm.trans
  rcases (show x%3=1 ∨ x%3=2 by omega) with e|e <;> rw [e] <;> decide

theorem at_three (i j v w S X E u : ℕ) (hw : w%3 ≠ 0) (hs : S%3 ≠ 0) :
    left j w S X ≡ right i j v w S X E + 12*u [MOD 3] := by
  have zero (a : ℕ) : 3*a ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have a : j*(6*X^2+1) ≡ j [MOD 3] := by
    rw [show j*(6*X^2+1) = j+3*(2*j*X^2) by ring]
    simp
  have b := (((cube_three j).mul_left 2).mul (unit_three w hw)).mul (unit_three S hs)
  have c := ((((cube_three i).add_left 2).mul_left 4).mul (unit_three w hw)).mul (unit_three S hs)
  have d : 24*v*E+6*X*j^2*w*S ≡ 0 [MOD 3] := by
    rw [show 24*v*E+6*X*j^2*w*S = 3*(8*v*E+2*X*j^2*w*S) by ring]
    apply zero
  have e : 12*u ≡ 0 [MOD 3] := by rw [show 12*u=3*(4*u) by ring]; apply zero
  refine (a.add b).trans (Nat.ModEq.trans ?_
    (((d.add c).add_right (2*(2+i))).add e).symm)
  rw [show j+2*j*1*1 = 3*j by ring,
      show 0+4*(2+i)*1*1+2*(2+i)+0 = 3*(4+2*i) by ring]
  exact (zero _).trans (zero _).symm

def lowTest (i j v : ℕ) : Prop :=
  ∀ x : Fin 32, ∀ e : Fin 4, ∃ a b : Fin 4,
    j*(6*x.val^2+1) ≡ 24*v*e.val + 2*(2+i) + 12*(1+a.val^2+i*b.val^2) [MOD 32]

theorem at_two {i j v w : ℕ} (hw : 16 ∣ w) (ok : lowTest i j v)
    (S X E : ℕ) : ∃ a b : ℕ,
    left j w S X ≡ right i j v w S X E + 12*(1+a^2+i*b^2) [MOD 32] := by
  obtain ⟨a,b,h⟩ := ok ⟨X%32,Nat.mod_lt _ (by decide)⟩ ⟨E%4,Nat.mod_lt _ (by decide)⟩
  refine ⟨a.val,b.val,?_⟩
  have xe := ((((Nat.mod_modEq X 32).pow 2).mul_left 6).add_right 1).mul_left j
  have ee : 24*v*(E%4) ≡ 24*v*E [MOD 32] := by
    have aux := ((Nat.mod_modEq E 4).mul_left' 8).mul_left (3*v)
    rw [show 24*v*(E%4) = 3*v*(8*(E%4)) by ring,
        show 24*v*E = 3*v*(8*E) by ring]
    exact aux
  have hz : 32 ∣ 2*w := by simpa using Nat.mul_dvd_mul_left 2 hw
  have l : 2*j^3*w^2*S^2 ≡ 0 [MOD 32] := by
    rw [show 2*j^3*w^2*S^2 = 2*w*(j^3*w*S^2) by ring]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hz _)
  have r : 6*X*j^2*w*S ≡ 0 [MOD 32] := by
    rw [show 6*X*j^2*w*S=2*w*(3*X*j^2*S) by ring]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hz _)
  have t : 4*(2+i^3)*w^2*S^2 ≡ 0 [MOD 32] := by
    rw [show 4*(2+i^3)*w^2*S^2=2*w*(2*(2+i^3)*w*S^2) by ring]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hz _)
  have l' := xe.symm.add l
  have r' := (((ee.symm.add r).add t).add_right (2*(2+i))).add_right (12*(1+a.val^2+i*b.val^2))
  simp only [add_zero] at l' r'
  exact (l'.trans h).trans r'.symm

def Family (i j v : ℕ) : Prop :=
  (i=2 ∧ j%8=4) ∨
  (i=2 ∧ j%32=0 ∧ v%4=0) ∨
  (i=1 ∧ (j%16=2 ∨ j%16=14) ∧ v%2=0) ∨
  (i=4 ∧ j%16=8 ∧ v%2=0) ∨
  (i=8 ∧ j%16=0 ∧ v%2=0)

set_option maxHeartbeats 4000000 in
theorem family_small {i j v : ℕ} (h : Family i j v) : lowTest i j v := by
  have aux (k d l : ℕ) (hk : k < 9) (hd : d < 32) (hl : l < 4) (hf : Family k d l) :
      lowTest k d l := by
    have rule : ∀ a : Fin 9, ∀ b : Fin 32, ∀ c : Fin 4,
        Family a.val b.val c.val → lowTest a.val b.val c.val := by
      unfold Family lowTest
      decide +kernel
    exact rule ⟨k,hk⟩ ⟨d,hd⟩ ⟨l,hl⟩ hf
  have h' : Family i (j%32) (v%4) := by unfold Family at *; omega
  have test := aux i (j%32) (v%4) (by unfold Family at h; omega) (by omega) (by omega) h'
  intro x e
  obtain ⟨a,b,he⟩ := test x e
  have hv : 24*(v%4) ≡ 24*v [MOD 32] := by
    have h8 := ((Nat.mod_modEq v 4).mul_left' 8).mul_left 3
    rw [show 24*(v%4)=3*(8*(v%4)) by ring, show 24*v=3*(8*v) by ring]
    exact h8
  exact ⟨a,b,((Nat.mod_modEq j 32).symm.mul_right _).trans (he.trans
    (((hv.mul_right e.val).add_right _).add_right _))⟩

theorem shift {i j v w S : ℕ} (hw : 16 ∣ w) (hw3 : w%3 ≠ 0) (he : v*w=33554432) (test : lowTest i j v) (hs : S%3 ≠ 0) (X E : ℕ) :
    ∃ r a b : ℕ, r < 311040 ∧ r ≡ 1+a^2+i*b^2 [MOD 8] ∧
      (j*w)*(6*X^2+1)+2*(j*w)^3*S^2 ≡
        805306368*E+6*X*(j*w)^2*S+4*(1^3+1^3+i^3)*w^3*S^2+
        2*(1+1+i)*w+12*w*r [MOD 12*w*311040] := by
  obtain ⟨a,b,h2⟩ := at_two hw test S X E
  have h3 := at_three i j v w S X E (1+a^2+i*b^2) hw3 hs
  have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 3)).mp ⟨h2,h3⟩
  obtain ⟨r,hr,hr8,heq⟩ := quotient (d:=12) h
  refine ⟨r,a,b,hr,hr8,?_⟩
  have eq : 805306368=24*(v*w) := by rw [he]
  rw [eq]
  unfold left right at heq
  convert heq.mul_left' w using 1 <;> ring

end PollockBands

theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1.H3 := by
  intro i j v w S X E he hw hs hf
  have fam : PollockBands.Family i j v := by unfold PollockBands.Family; omega
  have hi : i=1 ∨ i=2 ∨ i=4 ∨ i=8 := by omega
  have hd : w ∣ 33554432 := ⟨v, by rw [mul_comm,he]⟩
  have hw3 : w%3 ≠ 0 := fun e => (by decide : ¬ 3 ∣ 33554432)
    ((Nat.dvd_of_mod_eq_zero e).trans hd)
  obtain ⟨r,a,b,hr,hr8,hm⟩ := PollockBands.shift hw hw3 he
    (PollockBands.family_small fam) hs X E
  refine ⟨r,hr,hm,?_⟩
  intro m s hm t ht ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  apply PollockBands.bounded ht
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have e : t ≡ r [MOD 256] := ht'
    exact PollockBands.binary ((e.of_dvd (by decide : 8 ∣ 256)).trans hr8) 12
  · have h3 : ¬ 3 ∣ i := by rcases hi with rfl|rfl|rfl|rfl <;> decide
    exact PollockBands.good_prime (by decide : Nat.Prime 3) (by decide)
      (by decide) (by decide) h3 t 7
  · have h5 : ¬ 5 ∣ i := by rcases hi with rfl|rfl|rfl|rfl <;> decide
    exact PollockBands.good_prime (by decide : Nat.Prime 5) (by decide)
      (by decide) (by decide) h5 t 3
