import ThreeSquaresLib.Arith

/-!
For each odd nonsquare modulus a Jacobi symbol of value −1 exists.
A second CRT and Dirichlet supply arbitrarily large auxiliary primes.
The congruence demanded of the prime is −1 modulo 8, or −1 modulo 24
in the third case. This extra size requirement shortens the norm descent.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Octahedral.Rotation

theorem jacobi_mod {a b n : ℕ} (h : a ≡ b [MOD n]) :
    jacobiSym a n = jacobiSym b n :=
  jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)

theorem jacobi_extend {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (co : a.Coprime b)
    (h : ∃ x : ℕ, jacobiSym x a = -1) :
    ∃ x : ℕ, jacobiSym x (a*b) = -1 := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨w,hw,hw'⟩ := Nat.chineseRemainder co x 1
  refine ⟨w,?_⟩
  rw [jacobiSym.mul_right' _ ha.ne' hb.ne', jacobi_mod hw, jacobi_mod hw', hx,
      Nat.cast_one, jacobiSym.one_left, mul_one]

theorem jacobi_nontrivial (n : ℕ) (ho : Odd n) (hs : ¬IsSquare n) :
    ∃ x : ℕ, jacobiSym x n = -1 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hs (by exact ⟨0, rfl⟩)).elim
  | one => exact (hs (by exact ⟨1, rfl⟩)).elim
  | prime_pow p e hp he =>
    have he' : Odd e := Nat.not_even_iff_odd.mp fun h => hs (h.isSquare_pow p)
    have hpo := (Nat.odd_pow_iff he.ne').mp ho
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨w,hw⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by rw [ZMod.ringChar_zmod_n]; rw [Nat.odd_iff] at hpo; omega)
    refine ⟨w.val,?_⟩
    have h : jacobiSym w.val p = -1 := by
      apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
      simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hw
    rw [jacobiSym.pow_right,h,he'.neg_one_pow]
  | coprime a b ha hb hab ia ib =>
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp ho
    by_cases sa : IsSquare a
    · rw [mul_comm]
      exact jacobi_extend (by omega) (by omega) hab.symm (ib ob (fun sb => hs (sa.mul sb)))
    · exact jacobi_extend (by omega) (by omega) hab (ia oa sa)

theorem jacobi_prime {n d : ℕ} (b : ℕ) (hn : n%4 = 1) (hd : 1 < d)
    (co : n.Coprime d) (hs : ¬IsSquare n) :
    ∃ p : ℕ, b < p ∧ p.Prime ∧ p%d = d-1 ∧ jacobiSym p n = -1 := by
  obtain ⟨x,hx⟩ := jacobi_nontrivial n (Nat.odd_iff.mpr (by omega)) hs
  obtain ⟨w,hw,hw'⟩ := Nat.chineseRemainder co x (d-1)
  have hxn : x.Coprime n := by
    have h1 : (x:ℤ).gcd n = 1 := by
      by_contra h
      have := (jacobiSym.eq_zero_iff.mpr ⟨show n ≠ 0 by omega,h⟩)
      omega
    exact (Int.gcd_natCast_natCast _ _).symm.trans h1
  have hwc : w.Coprime (n*d) :=
    Nat.coprime_mul_iff_right.mpr ⟨hw.gcd_eq.trans hxn,hw'.gcd_eq.trans
      ((Nat.coprime_self_sub_left (by omega : 1 ≤ d)).mpr (Nat.coprime_one_left d))⟩
  obtain ⟨p,hb,hp,h⟩ := Nat.forall_exists_prime_gt_and_zmodEq b
    (show n*d ≠ 0 from Nat.mul_ne_zero (by omega) (by omega)) hwc.isCoprime
  have h' := Int.natCast_modEq_iff.mp h
  refine ⟨p,hb,hp,?_,(jacobi_mod ((h'.of_dvd (dvd_mul_right _ _)).trans hw)).trans hx⟩
  exact Eq.trans (show p%d = (d-1)%d from (h'.of_dvd (dvd_mul_left _ _)).trans hw')
    (Nat.mod_eq_of_lt (by omega))


/-- The size inequality gives a starting element for strict norm descent. -/
theorem prime_root {n L d : ℕ} (hn : n%4 = 1) (hs : ¬IsSquare n)
    (hd : 1 < d) (co : n.Coprime d) (hl : 0 < L)
    (j : ∀ p : ℕ, p%d = d-1 → Odd p ∧ jacobiSym (-(L:ℤ)) p = -1) :
    ∃ (p : ℕ) (s : ℤ), p.Prime ∧ p%d = d-1 ∧
      0 < s^2 + (L:ℤ)*n ∧ s^2 + (L:ℤ)*n < (p:ℤ)^2 ∧
      (p:ℤ) ∣ s^2 + (L:ℤ)*n := by
  obtain ⟨p,hlp,hp,hmod,hj⟩ := jacobi_prime (L*n) hn hd co hs
  obtain ⟨hop,hL⟩ := j p hmod
  have J : jacobiSym (-(L:ℤ)*n) p = 1 := by
    rw [jacobiSym.mul_left,hL,jacobiSym.quadratic_reciprocity_one_mod_four hn hop,hj]
    norm_num
  have := Fact.mk hp
  obtain ⟨w,hw⟩ := ZMod.isSquare_of_jacobiSym_eq_one J
  refine ⟨p,w.val,hp,hmod,?_,?_,?_⟩
  · have hn0 : 0 < n := by omega
    positivity
  · have hh : (L:ℤ)*n < p := by exact_mod_cast hlp
    have h1 : (w.val:ℤ)+1 ≤ p := by have := w.val_lt; omega
    nlinarith [Int.natCast_nonneg w.val]
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hw]
    push_cast
    ring

theorem prime8 {n L : ℕ} (hn : n%8 = 1) (hs : ¬IsSquare n) (hl : L = 1 ∨ L = 2) :
    ∃ (p : ℕ) (s : ℤ), p.Prime ∧ p%8 = 7 ∧
      0 < s^2 + (L:ℤ)*n ∧ s^2 + (L:ℤ)*n < (p:ℤ)^2 ∧
      (p:ℤ) ∣ s^2 + (L:ℤ)*n := by
  have hco : n.Coprime 8 := (show n ≡ 1 [MOD 8] from hn).gcd_eq.trans (Nat.coprime_one_left _)
  refine prime_root (by omega) hs (by decide) hco (by omega) ?_
  intro p hp
  have ho := Nat.odd_iff.mpr (show p%2 = 1 by omega)
  refine ⟨ho,?_⟩
  rw [jacobiSym.mod_right _ ho]
  rcases hl with rfl|rfl
  · change jacobiSym (-1) (p%4) = -1
    rw [show p%4 = 3 by omega]
    decide +kernel
  · change jacobiSym (-2) (p%8) = -1
    rw [hp]
    decide +kernel

theorem prime24 {n : ℕ} (hn : n%24 = 1) (hs : ¬IsSquare n) :
    ∃ (p : ℕ) (s : ℤ), p.Prime ∧ p%24 = 23 ∧
      0 < s^2 + 3*(n:ℤ) ∧ s^2 + 3*(n:ℤ) < (p:ℤ)^2 ∧
      (p:ℤ) ∣ s^2 + 3*(n:ℤ) := by
  have hco : n.Coprime 24 := (show n ≡ 1 [MOD 24] from hn).gcd_eq.trans (Nat.coprime_one_left _)
  refine prime_root (L:=3) (by omega) hs (by decide) hco (by decide) ?_
  intro p hp
  have ho := Nat.odd_iff.mpr (show p%2 = 1 by omega)
  refine ⟨ho,?_⟩
  rw [jacobiSym.mod_right _ ho]
  change jacobiSym (-3) (p%12) = -1
  rw [show p%12 = 11 by omega]
  decide +kernel

end Octahedral.Rotation
