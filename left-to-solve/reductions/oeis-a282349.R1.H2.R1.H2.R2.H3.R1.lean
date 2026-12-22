import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2

-- Reduction oeis-a282349.R1.H2.R1.H2.R2.H3.R1 of oeis-a282349.R1.H2.R1.H2.R2.H3
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Adapted from my work on Pollock's octahedral conjecture.
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture
--
-- The steps separate the arithmetic period, the square-class lifting
-- lemma, a family of uniform bands and the remaining covering problem.
-- No representation or coverage result is used without a hypothesis.
-- All intervals in the last step concern the original integer grid.

namespace OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1

-- The congruence itself forces the 2-part of w to divide J. This permits
-- using a period smaller by 2^25 in each of the three modular inputs.
def H1 : Prop :=
  ∀ w J f g i r S X E s x e : ℕ,
    w ∣ 53496602689536 →
    s ≡ S [MOD 5950778711040] → x ≡ X [MOD 5950778711040] →
    e ≡ E [MOD 5950778711040] →
    J*(6*x^2+1)+2*J^3*s^2 ≡
      805306368*e+6*x*J^2*s+4*(f^3+g^3+i^3)*w^3*s^2+
      2*(f+g+i)*w+12*w*r [MOD 12*w*311040] →
    J*(6*X^2+1)+2*J^3*S^2 ≡
      805306368*E+6*X*J^2*S+4*(f^3+g^3+i^3)*w^3*S^2+
      2*(f+g+i)*w+12*w*r [MOD 12*w*311040]

-- At each prime only the unit digits at the relevant valuations are needed.
-- The last two valuations suffice in the zero class, by scaling by squares.
def H2 : Prop :=
  ∀ A B C h r : ℕ,
    (∀ p d : ℕ, (p,d) ∈ [(2,8),(3,5),(5,1)] →
      ∀ k u : ℕ, k ≤ d+1 → u < p^(if p=2 then 3 else 1) → u%p ≠ 0 →
      p^k*u ≡ r [MOD p^(min d (k+(if p=2 then 3 else 1)))] →
      ∃ x y z : ℕ, h*(A*x^2+B*y^2+C*z^2) ≡ p^k*u [MOD p^(k+(if p=2 then 3 else 1))]) →
    ∀ m b : ℕ, (m,b) ∈ [(4096,256),(2187,243),(125,5)] →
       ∀ t : ℕ, t < m → t%b=r%b →
       ∃ x y z : ℕ, x < m ∧ y < m ∧ z < m ∧ (h*(A*x^2+B*y^2+C*z^2))%m=t

-- A uniform shift for the forms (1,1,i), including the three local tests.
-- There is no bound on S, X or E here.
def H3 : Prop :=
  ∀ i j v w S X E : ℕ, v*w=33554432 → 16 ∣ w → S%3 ≠ 0 →
    ((i=2 ∧ (j%8=4 ∨ j%32=0 ∧ v%4=0)) ∨
      (v%2=0 ∧ ((i=1 ∧ (j%16=2 ∨ j%16=14)) ∨
      (i=4 ∧ j%16=8) ∨ (i=8 ∧ j%16=0)))) →
    ∃ r : ℕ, r<311040 ∧
    (j*w)*(6*X^2+1)+2*(j*w)^3*S^2 ≡
      805306368*E+6*X*(j*w)^2*S+4*(1^3+1^3+i^3)*w^3*S^2+
      2*(1+1+i)*w+12*w*r [MOD 12*w*311040] ∧
    (∀ m b : ℕ, (m,b) ∈ [(4096,256),(2187,243),(125,5)] →
       ∀ t : ℕ, t < m → t%b=r%b →
       ∃ x y z : ℕ, x < m ∧ y < m ∧ z < m ∧ (1*(1*x^2+1*y^2+i*z^2))%m=t)

-- It remains to cover points outside the bands. The norms are tested
-- using unit digits at two, three and five for a single common substitution.
def H4 : Prop :=
  ∀ y z S X E : ℕ, 60817408≤y → y<122683392 → z<268435456 →
    S<5950778711040 → X<5950778711040 → E<5950778711040 →
    S%2=0 → S%3≠0 → S%5≠0 →
    ¬(∃ i j v w c : ℕ, v*w=33554432 ∧ 16∣w ∧ i*w≤122683392 ∧
      ((i=2 ∧ (j%8=4 ∨ j%32=0 ∧ v%4=0)) ∨
      (v%2=0 ∧ ((i=1 ∧ (j%16=2 ∨ j%16=14)) ∨
      (i=4 ∧ j%16=8) ∨ (i=8 ∧ j%16=0)))) ∧ z<j*w ∧ j*w+c=y+z ∧
      (c+1)^3+2*(2+i^3)*w^3+536870912≤y^3 ∧
      (y+1)^3≤(c+1)^3+(2*(2+i^3)+6)*w^3) →
    ∃ w J c f g i a r A B C h p q l : ℕ,
    0<w ∧ w∣53496602689536 ∧ z<J ∧ J+c=y+z ∧
    0<a ∧ a ≤ f ∧ a ≤ g ∧ a ≤ i ∧
    f*w≤122683392 ∧ g*w≤122683392 ∧ i*w≤122683392 ∧
    (c+1)^3+2*(f^3+g^3+i^3)*w^3+536870912≤y^3 ∧
    (y+1)^3≤(c+1)^3+(2*(f^3+g^3+i^3)+6*a^3)*w^3 ∧
    r<311040 ∧ J*(6*X^2+1)+2*J^3*S^2 ≡
      805306368*E+6*X*J^2*S+4*(f^3+g^3+i^3)*w^3*S^2+
      2*(f+g+i)*w+12*w*r [MOD 12*w*311040] ∧
    (A,B,C)∈[(1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(1,1,8),(1,1,9),(1,1,12),(1,1,16),(1,1,24),(1,2,2),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,2,8),(1,2,10),(1,2,16),(1,2,32),(1,3,3),(1,3,4),(1,3,6),(1,3,9),(1,3,10),(1,3,12),(1,3,18),(1,3,30),(1,3,36),(1,4,4),(1,4,6),(1,4,8),(1,4,12),(1,4,16),(1,4,24),(1,4,36),(1,5,5),(1,5,8),(1,5,10),(1,5,25),(1,5,40),(1,6,6),(1,6,9),(1,6,16),(1,6,18),(1,6,24),(1,8,8),(1,8,16),(1,8,24),(1,8,32),(1,8,40),(1,8,64),(1,9,9),(1,9,12),(1,9,24),(1,10,30),(1,12,12),(1,16,16),(1,16,24),(1,16,48),(1,24,24),(1,24,72),(1,40,120),(1,48,144),(2,2,3),(2,3,3),(2,3,6),(2,3,8),(2,3,9),(2,3,12),(2,3,18),(2,3,48),(2,5,6),(2,5,10),(2,5,15),(2,6,9),(2,6,15),(3,3,4),(3,3,8),(3,4,4),(3,4,12),(3,4,36),(3,8,8),(3,8,12),(3,8,24),(3,8,48),(3,8,72),(3,10,30),(3,16,48),(3,40,120),(5,6,15),(5,8,24),(5,8,40),(8,9,24),(8,15,24)] ∧ h∣62208 ∧
    f*p^2=h*A ∧ g*q^2=h*B ∧ i*l^2=h*C ∧
    (∀ p d : ℕ, (p,d)∈[(2,8),(3,5),(5,1)] →
      let e := if p=2 then 3 else 1
      ∀ k u : ℕ, k≤d+1 → u<p^e → u%p≠0 →
      p^k*u≡r [MOD p^(min d (k+e))] →
      ∃ x y z : ℕ, h*(A*x^2+B*y^2+C*z^2)≡p^k*u [MOD p^(k+e)])

open Nat (mod_modEq)

set_option maxHeartbeats 2600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a282349_R1_H2_R1_H2_R2.H3 := by
  intro period lift band rest y z S X E hy hy' hz _ _ _ h2 h3 h5
  by_cases covered : (∃ i j v w c : ℕ, v*w=33554432 ∧ 16∣w ∧ i*w≤122683392 ∧
      ((i=2 ∧ (j%8=4 ∨ j%32=0 ∧ v%4=0)) ∨
      (v%2=0 ∧ ((i=1 ∧ (j%16=2 ∨ j%16=14)) ∨
      (i=4 ∧ j%16=8) ∨ (i=8 ∧ j%16=0)))) ∧ z<j*w ∧ j*w+c=y+z ∧
      (c+1)^3+2*(2+i^3)*w^3+536870912≤y^3 ∧
      (y+1)^3≤(c+1)^3+(2*(2+i^3)+6)*w^3)
  · obtain ⟨i,j,v,w,c,scale,d16,small,family,hj,hc,hlo,hhi⟩ := covered
    have hw : w ∣ 33554432 := ⟨v, by rw [mul_comm,scale]⟩
    have pos := Nat.pos_of_dvd_of_pos hw (by decide)
    have le : w ≤ 122683392 := (Nat.le_of_dvd (by decide) hw).trans (by decide)
    have good : i=1 ∨ i=2 ∨ i=4 ∨ i=8 := by omega
    obtain ⟨r,hr,hm,localTest⟩ := band i j v w S X E scale d16 h3 family
    refine ⟨w,j*w,c,1,1,i,1,r,1,1,i,1,1,1,1,pos,hw.trans (by decide),hj,hc,
      by decide,le_rfl,le_rfl,by omega,?_,?_,small,?_,?_,hr,hm,?_,by decide,
      rfl,rfl,?_,localTest 4096 256 (by decide),localTest 2187 243 (by decide),
      localTest 125 5 (by decide)⟩
    · simpa only [one_mul] using le
    · simpa only [one_mul] using le
    · exact hlo
    · exact hhi
    · rcases good with rfl|rfl|rfl|rfl <;> decide
    · simp
  let D := 5950778711040
  have hd : 0 < D := by decide
  obtain ⟨w,J,c,f,g,i,a,r,A,B,C,h,p,q,l,hw,divw,hj,hc,ha,hf,hg,hi,
    hf',hg',hi',lo,up,hr,hm,inList,divh,hp,hq,hl,digits⟩ :=
    rest y z (S%D) (X%D) (E%D) hy hy' hz (Nat.mod_lt _ hd)
      (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ D)]; exact h2)
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ D)]; exact h3)
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ D)]; exact h5) covered
  have hm' := period w J f g i r S X E (S%D) (X%D) (E%D) divw
    (mod_modEq _ _) (mod_modEq _ _) (mod_modEq _ _) hm
  have allLocal := lift A B C h r digits
  exact ⟨w,J,c,f,g,i,a,r,A,B,C,h,p,q,l,hw,divw,hj,hc,ha,hf,hg,hi,
    hf',hg',hi',lo,up,hr,hm',inList,divh,hp,hq,hl,
    allLocal 4096 256 (by decide),allLocal 2187 243 (by decide),
    allLocal 125 5 (by decide)⟩

end OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1
