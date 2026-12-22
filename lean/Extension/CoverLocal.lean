import RegularTable

/-!
A family of rectangular subdomains of Lemma 4.1. All five coordinates
are quantified. Only the rectangular bounds are specialized. The
construction uses the triples (1,1,i) and powers of two for the scale.
-/
set_option autoImplicit false

namespace Octahedral.Cover

/-- The conclusion at one point of the original grid. The list is the
same list as in H3, by definitional equality. -/
def Point (y z S X E : ℕ) : Prop :=
  ∃ w J c f g i a r A B C h p q l : ℕ,
    0<w ∧ w ∣ 53496602689536 ∧ z+1 ≤ J ∧ J+c=y+z ∧
    0<a ∧ a ≤ f ∧ a ≤ g ∧ a ≤ i ∧
    f*w ≤ 122683392 ∧ g*w ≤ 122683392 ∧ i*w ≤ 122683392 ∧
    (c+1)^3+2*(f^3+g^3+i^3)*w^3+536870912 ≤ y^3 ∧
    (y+1)^3 ≤ (c+1)^3+(2*(f^3+g^3+i^3)+6*a^3)*w^3 ∧
    r<311040 ∧
    J*(6*X^2+1)+2*J^3*S^2 ≡
      805306368*E+6*X*J^2*S+4*(f^3+g^3+i^3)*w^3*S^2+
      2*(f+g+i)*w+12*w*r [MOD 12*w*311040] ∧
    (A,B,C) ∈ listed ∧ h ∣ 62208 ∧
    f*p^2=h*A ∧ g*q^2=h*B ∧ i*l^2=h*C ∧
    (∀ t : ℕ, t<4096 → t%256=r%256 →
        ∃ U V W : ℕ, U<4096 ∧ V<4096 ∧ W<4096 ∧
          (h*(A*U^2+B*V^2+C*W^2))%4096=t) ∧
    (∀ t : ℕ, t<2187 → t%243=r%243 →
        ∃ U V W : ℕ, U<2187 ∧ V<2187 ∧ W<2187 ∧
          (h*(A*U^2+B*V^2+C*W^2))%2187=t) ∧
    (∀ t : ℕ, t<125 → t%5=r%5 →
        ∃ U V W : ℕ, U<125 ∧ V<125 ∧ W<125 ∧
          (h*(A*U^2+B*V^2+C*W^2))%125=t)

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
    ∃ U V W : ℕ, U<m ∧ V<m ∧ W<m ∧ (1*(1*U^2+1*V^2+i*W^2))%m=t := by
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

/-- Each of these low classes has a global representation, using only
a row whose regularity has already been proved. -/
theorem global {i t v w : ℕ} (form : (1,1,i) ∈ Transfer.provedForms)
    (h3 : ¬3 ∣ i) (h5 : ¬5 ∣ i) (h : t ≡ 1+v^2+i*w^2 [MOD 8]) :
    ∃ x y z : ℕ, t = 1*x^2+1*y^2+i*z^2 := by
  apply Transfer.proved_regular (1,1,i) form t
  apply all_moduli
  intro p hp n
  have hu : ¬p ∣ 1 := hp.not_dvd_one
  by_cases h2 : p = 2
  · subst p; exact binary h n
  by_cases e3 : p = 3
  · subst p; exact good_prime hp h2 hu hu h3 _ _
  by_cases e5 : p = 5
  · subst p; exact good_prime hp h2 hu hu h5 _ _
  have listed_i : (1,1,i) ∈ listed := by
    have sub : Transfer.provedForms.all (fun t => decide (t ∈ listed)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp sub _ form)
  simpa only [one_mul] using away_from_thirty hp h2 e3 e5 (listed_factors _ _ _ listed_i)
    (by decide : 1 ∣ 62208) t n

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

/-- Use the *same* compatible form for all three primes. -/
def Eligible (i j v w : ℕ) : Prop :=
  (1,1,i) ∈ Transfer.provedForms ∧ (1,1,i) ∈ listed ∧ 0 < i ∧
  (¬3 ∣ i) ∧ (¬5 ∣ i) ∧ 0 < w ∧ 16 ∣ w ∧ w%3 ≠ 0 ∧
  w ∣ 53496602689536 ∧ v*w=33554432 ∧ w ≤ 122683392 ∧
  i*w ≤ 122683392 ∧ lowTest i j v

theorem shift {i j v w S : ℕ} (ok : Eligible i j v w) (hs : S%3 ≠ 0) (X E : ℕ) :
    ∃ r a b : ℕ, r < 311040 ∧ r ≡ 1+a^2+i*b^2 [MOD 8] ∧
      (j*w)*(6*X^2+1)+2*(j*w)^3*S^2 ≡
        805306368*E+6*X*(j*w)^2*S+4*(1^3+1^3+i^3)*w^3*S^2+
        2*(1+1+i)*w+12*w*r [MOD 12*w*311040] := by
  obtain ⟨_,_,_,_,_,_,hw,hw3,_,he,_,_,test⟩ := ok
  obtain ⟨a,b,h2⟩ := at_two hw test S X E
  have h3 := at_three i j v w S X E (1+a^2+i*b^2) hw3 hs
  have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 3)).mp ⟨h2,h3⟩
  obtain ⟨r,hr,hr8,heq⟩ := quotient (d:=12) h
  refine ⟨r,a,b,hr,hr8,?_⟩
  have eq : 805306368=24*(v*w) := by rw [he]
  rw [eq]
  unfold left right at heq
  convert heq.mul_left' w using 1 <;> ring

theorem local_all {i r a b : ℕ} (form : (1,1,i) ∈ Transfer.provedForms)
    (h3 : ¬3 ∣ i) (h5 : ¬5 ∣ i) (hr : r ≡ 1+a^2+i*b^2 [MOD 8])
    (t : ℕ) (ht : t < 4096) (he : t%256 = r%256) :
    ∃ U V W : ℕ, U<4096 ∧ V<4096 ∧ W<4096 ∧
          (1*(1*U^2+1*V^2+i*W^2))%4096=t := by
  have h : t ≡ r [MOD 256] := he
  obtain ⟨x,y,z,h⟩ := global form h3 h5 ((h.of_dvd (by decide : 8 ∣ 256)).trans hr)
  exact bounded ht ⟨x,y,z,by rw [h]⟩

end Octahedral.Cover
