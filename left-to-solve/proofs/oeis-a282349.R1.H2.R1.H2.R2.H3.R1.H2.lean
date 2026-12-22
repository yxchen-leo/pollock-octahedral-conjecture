import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1

-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H2
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Adapted from my work on Pollock's octahedral conjecture (PrecisionLift).
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture
-- Unit-square lifting and a two-valuation tail for the zero class.

namespace PollockDigits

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

theorem scale_mod {A B C m d : ℕ} (h : HasMod A B C m d) (t : ℕ) :
    HasMod A B C (m*t^2) d := by
  obtain ⟨x,y,z,e⟩ := h
  refine ⟨x*t,y*t,z*t,?_⟩
  convert e.mul_right (t^2) using 1
  ring

/-- A solution at precision k + eps p suffices for a target of order k.
Scale all coordinates by one unit, after factoring p^k from the value. -/
theorem unit_lift {A B C p m k : ℕ} (hp : Nat.Prime p)
    (hm : ¬p ∣ m) (h : HasMod A B C (p^k*m) (p^(k+eps p))) (n : ℕ) :
    HasMod A B C (p^k*m) (p^n) := by
  obtain ⟨x,y,z,he⟩ := h
  rw [pow_add] at he
  have hd := (he.dvd_iff (dvd_mul_right (p^k) (p^eps p))).mpr (dvd_mul_right _ _)
  obtain ⟨a,ha⟩ := hd
  rw [ha] at he
  have h1 := Nat.ModEq.mul_left_cancel' (pow_ne_zero k hp.ne_zero) he
  have pos : 0 < eps p := by unfold eps; split <;> decide
  have hu : ¬p ∣ a := fun e => hm ((h1.dvd_iff (dvd_pow_self p (by omega))).mp e)
  obtain ⟨u,eu⟩ := square_lift (z:=0) hp hu (by simpa using h1) n
  rw [zero_add] at eu
  refine ⟨x*u,y*u,z*u,?_⟩
  rw [show A*(x*u)^2+B*(y*u)^2+C*(z*u)^2 =
      (A*x^2+B*y^2+C*z^2)*u^2 by ring, ha, mul_assoc]
  exact eu.mul_left _

theorem lift_local {A B C h r p d : ℕ} (hp : Nat.Prime p)
    (check : ∀ k u : ℕ, k ≤ d+1 → u < p^eps p → u%p ≠ 0 →
      p^k*u ≡ r [MOD p^(min d (k+eps p))] →
      ∃ x y z : ℕ, h*(A*x^2+B*y^2+C*z^2) ≡ p^k*u [MOD p^(k+eps p)])
    (t : ℕ) (ht : t < p^(d+1+eps p)) (hr : t%p^d=r%p^d) :
    ∃ x y z : ℕ, x < p^(d+1+eps p) ∧ y < p^(d+1+eps p) ∧ z < p^(d+1+eps p) ∧
      (h*(A*x^2+B*y^2+C*z^2))%p^(d+1+eps p)=t := by
  let M := p^(d+1+eps p)
  have rep : HasMod (h*A) (h*B) (h*C) t M := by
    by_cases hz : t=0
    · exact ⟨0,0,0,by simp [hz,Nat.ModEq]⟩
    obtain ⟨k,b,hb,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz p hp.ne_one
    let e := (k-d)/2
    let l := k-2*e
    have le : k ≤ d ∨ d ≤ l := by unfold l e; omega
    have ll : l ≤ d+1 := by unfold l e; omega
    have scaled : t = p^l*b*(p^e)^2 := by
      rw [eq, ← pow_mul, mul_right_comm, ← pow_add, mul_comm e 2,
        show l+2*e = k by unfold l e; omega]
    have cls : p^l*b ≡ r [MOD p^d] := by
      refine Nat.ModEq.trans ?_ (show t ≡ r [MOD p^d] from hr)
      rcases le with hh|hh
      · rw [show l=k by unfold l e; omega, eq]
      · have dvd : p^d ∣ p^l*b := dvd_mul_of_dvd_left (pow_dvd_pow _ hh) _
        rw [scaled]
        exact (Nat.modEq_zero_iff_dvd.mpr dvd).trans
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dvd _)).symm
    let u := b % p^eps p
    have un : u%p ≠ 0 := by
      unfold u
      have ep : 0 < eps p := by unfold eps; split <;> decide
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p ep.ne')]
      exact fun h0 => hb (Nat.dvd_of_mod_eq_zero h0)
    have low : p^l*u ≡ p^l*b [MOD p^(l+eps p)] := by
      rw [pow_add]
      exact (Nat.mod_modEq b _).mul_left' _
    have hu : p^l*u ≡ r [MOD p^(min d (l+eps p))] :=
      (low.of_dvd (pow_dvd_pow _ (min_le_right _ _))).trans
        (cls.of_dvd (pow_dvd_pow _ (min_le_left _ _)))
    obtain ⟨x,y,z,localRep⟩ := check l u ll (Nat.mod_lt _ (pow_pos hp.pos _)) un hu
    have base : HasMod (h*A) (h*B) (h*C) (p^l*b) (p^(l+eps p)) := by
      refine ⟨x,y,z,?_⟩
      rw [show h*A*x^2+h*B*y^2+h*C*z^2=h*(A*x^2+B*y^2+C*z^2) by ring]
      exact localRep.trans low
    rw [scaled]
    exact scale_mod (unit_lift hp hb base _) (p^e)
  obtain ⟨x,y,z,rep⟩ := rep
  have hm : 0 < M := pow_pos hp.pos _
  refine ⟨x%M,y%M,z%M,Nat.mod_lt _ hm,Nat.mod_lt _ hm,Nat.mod_lt _ hm,?_⟩
  have k := ((((Nat.mod_modEq x M).pow 2).mul_left A).add
    (((Nat.mod_modEq y M).pow 2).mul_left B)).add (((Nat.mod_modEq z M).pow 2).mul_left C)
  rw [show h*A*x^2+h*B*y^2+h*C*z^2=h*(A*x^2+B*y^2+C*z^2) by ring] at rep
  exact Eq.trans (show _ % M = t % M from (k.mul_left h).trans rep) (Nat.mod_eq_of_lt ht)

end PollockDigits

theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1.H2 := by
  intro A B C h r tests m b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
  rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact PollockDigits.lift_local (d:=8) Nat.prime_two (tests 2 8 (by decide))
  · exact PollockDigits.lift_local (d:=5) (by decide : Nat.Prime 3) (tests 3 5 (by decide))
  · exact PollockDigits.lift_local (d:=1) (by decide : Nat.Prime 5) (tests 5 1 (by decide))
