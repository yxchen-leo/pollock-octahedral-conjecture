import SmallMarkers
import AuxiliaryPrime

/-!
Prime selection for the ternary construction. The two CRT conditions
are p ≡ −s modulo the odd part t and p ≡ u modulo M. Reciprocity
reduces the Jacobi symbol to two symbols of bounded modulus.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Mordell

theorem get_prime {s t M u : ℕ} (b : ℕ) (ht : 0 < t) (hM : 0 < M)
    (co : t.Coprime M) (hs : s ∣ M) (hu : u.Coprime M) :
    ∃ p : ℕ, b < p ∧ p.Prime ∧ t ∣ p+s ∧ u ≡ p [MOD M] := by
  have st : s.Coprime t := Nat.Coprime.of_dvd hs (dvd_refl _) co.symm
  have tc : (t-1).Coprime t :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ t)).mpr (Nat.coprime_one_left t)
  obtain ⟨w,hw,hwu⟩ := Nat.chineseRemainder co ((t-1)*s) u
  have hwc : w.Coprime (t*M) := Nat.coprime_mul_iff_right.mpr
    ⟨hw.gcd_eq.trans (Nat.coprime_mul_iff_left.mpr ⟨tc,st⟩),hwu.gcd_eq.trans hu⟩
  obtain ⟨p,hb,hp,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq b
    (show t*M ≠ 0 by positivity) hwc.isCoprime
  have e := Int.natCast_modEq_iff.mp he
  refine ⟨p,hb,hp,?_,((e.of_dvd (dvd_mul_left _ _)).trans hwu).symm⟩
  have h := ((e.of_dvd (dvd_mul_right _ _)).trans hw).add_right s
  rw [show (t-1)*s+s = t*s by rw [← Nat.succ_mul, show (t-1).succ = t by omega]] at h
  exact (h.dvd_iff (dvd_refl _)).mpr (dvd_mul_right _ _)

def symbol (s r l i u : ℕ) : ℤ :=
  jacobiSym (-((l*r:ℕ):ℤ)) u *
    (if i%4 = 3 ∧ u%4 = 3 then -jacobiSym (-(s:ℤ)) i else jacobiSym (-(s:ℤ)) i)

theorem symbol_at {s r l t M u p : ℕ}
    (ht : t%2 = 1) (hu : u%2 = 1) (hp : p%2 = 1)
    (h4 : 4 ∣ M) (hs : 4*s ∣ M) (hl : 4*(l*r) ∣ M)
    (hpt : t ∣ p+s) (hpu : u ≡ p [MOD M]) :
    jacobiSym (-((l*r*t:ℕ):ℤ)) p = symbol s r l (t%M) u := by
  have e := Nat.mod_modEq t M
  have hi : t%M%2 = 1 := Eq.trans (e.of_dvd (dvd_trans (by decide : 2 ∣ 4) h4)) ht
  have ea : jacobiSym (-((l*r:ℕ):ℤ)) p = jacobiSym (-((l*r:ℕ):ℤ)) u := by
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr hp),jacobiSym.mod_right _ (Nat.odd_iff.mpr hu)]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    rw [show p%(4*(l*r)) = u%(4*(l*r)) from (hpu.of_dvd hl).symm]
  have eb : jacobiSym p t = jacobiSym (-(s:ℤ)) (t%M) := by
    have h : (p:ℤ) ≡ -(s:ℤ) [ZMOD (t:ℤ)] := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      rw [sub_neg_eq_add]
      apply Int.emod_eq_zero_of_dvd
      exact_mod_cast hpt
    rw [jacobiSym.mod_left' h,jacobiSym.mod_right _ (Nat.odd_iff.mpr ht),
      jacobiSym.mod_right _ (Nat.odd_iff.mpr hi)]
    simp only [Int.natAbs_neg,Int.natAbs_natCast]
    rw [show t%M%(4*s) = t%(4*s) from e.of_dvd hs]
  unfold symbol
  rw [show -((l*r*t:ℕ):ℤ) = -((l*r:ℕ):ℤ) * (t:ℤ) by push_cast; ring,
    jacobiSym.mul_left,ea,← jacobiSym.quadratic_reciprocity_if ht hp,eb,
    show t%M%4 = t%4 from e.of_dvd h4,show u%4 = p%4 from hpu.of_dvd h4]

theorem first_entry {p s r t : ℕ} (h : t ∣ p+s) (ht : t%2 = 1)
    (hr : r = 1 ∨ r = 2 ∧ s%2 = 1) (hp : p%2 = 1) :
    ∃ a : ℤ, a*r*t = p+(s:ℤ) := by
  obtain ⟨v,hv⟩ := h
  have hd : r ∣ v := by
    rcases hr with rfl|⟨rfl,hs⟩
    · exact one_dvd _
    have h' : t*v%2 = 0 := by omega
    rw [Nat.mul_mod,ht,one_mul,Nat.mod_mod] at h'
    exact Nat.dvd_of_mod_eq_zero h'
  obtain ⟨a,ha⟩ := hd
  refine ⟨a,?_⟩
  have e : a*r*t = p+s := by rw [hv,ha]; ring
  exact_mod_cast e

theorem last_entries {p l r t : ℕ} (hp : p.Prime) (h0 : 0 < l*r*t)
    (h1 : l*r*t < p) (hJ : jacobiSym (-((l*r*t:ℕ):ℤ)) p = 1) :
    ∃ b c : ℤ, c*p = l+(r:ℤ)*t*b^2 := by
  have hn : ((l*r*t:ℕ) : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun d => (not_le.mpr h1) (Nat.le_of_dvd h0 d)
  obtain ⟨b,c,hc⟩ := ThreeSquares.exists_b_of_prime hp hn hJ
  push_cast at hc
  exact ⟨l*b,l*c,by linear_combination -(l:ℤ)*hc⟩

end Octahedral.Mordell
