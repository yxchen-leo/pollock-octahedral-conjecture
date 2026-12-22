import SevenMatrix

/-! Recover a nonzero square minor at each ramified odd prime. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Seven

open Mordell

def squareClass (q : ℕ) (z : ℤ) : Bool :=
  if q == 3 then z == 1 else z == 1 || z == 2 || z == 4

def residueTest (q k s r l i u : ℕ) : Bool :=
  squareClass q (((k:ℤ)*s*u)%q) ||
  (s%q == 0 && (List.range q).all (fun z =>
    !((((r:ℤ)*i)*z)%q == (l:ℤ)%q) || squareClass q z))

theorem residueTest_sound {q k s r l i u t p : ℕ} (hq : 0 < q)
    (h : residueTest q k s r l i u) (ht : i ≡ t [MOD q]) (hp : u ≡ p [MOD q])
    {a b c : ℤ} (ha : a*r*t = k*(p+(k:ℤ)*s)) (hc : c*((k:ℤ)*p) = l+(r:ℤ)*t*b^2) :
    ∃ x y, squareClass q (minor (form k s r t a b c) x y % q) = true := by
  simp only [residueTest,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  rcases h with h|⟨hs,h⟩
  · refine ⟨e₁,e₂,?_⟩
    have hu := (Int.natCast_modEq_iff.mpr hp).mul_left ((k:ℤ)*s)
    unfold Int.ModEq at hu
    rwa [first ha,← hu]
  let z := minor (form k s r t a b c) e₂ e₃
  have hEq : (r:ℤ)*t*z = (l:ℤ)+k*s*(k*c) := last ha hc
  have hq' : 0 < (q:ℤ) := by omega
  have hn := Int.emod_nonneg z hq'.ne'
  have hlt := Int.emod_lt_of_pos z hq'
  have hz := h (z%q).toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg hn] at hz
  have e : (r:ℤ)*i*(z%q) ≡ (l:ℤ) [ZMOD (q:ℤ)] := by
    apply (((Int.natCast_modEq_iff.mpr ht).mul_left (r:ℤ)).mul (Int.mod_modEq z q)).trans
    rw [hEq]
    have hd := Int.natCast_modEq_iff.mpr (show s ≡ 0 [MOD q] from hs)
    simpa using (((hd.mul_left (k:ℤ)).mul_right (k*c)).add_left (l:ℤ))
  unfold Int.ModEq at e
  refine ⟨e₂,e₃,?_⟩
  simpa [e] using hz

theorem markers {k s r l t u p : ℕ}
    (h3 : residueTest 3 k s r l (t%168) u)
    (h7 : residueTest 7 k s r l (t%168) u) (hp : u ≡ p [MOD 168])
    {a b c : ℤ} (ha : a*r*t = k*(p+(k:ℤ)*s)) (hc : c*((k:ℤ)*p) = l+(r:ℤ)*t*b^2) :
    Marked (form k s r t a b c) := by
  have ht := Nat.mod_modEq t 168
  obtain ⟨x,y,ex⟩ := residueTest_sound (by decide) h3
    (ht.of_dvd (by decide)) (hp.of_dvd (by decide)) ha hc
  obtain ⟨v,w,ev⟩ := residueTest_sound (by decide) h7
    (ht.of_dvd (by decide)) (hp.of_dvd (by decide)) ha hc
  exact ⟨⟨x,y,by simpa [squareClass] using ex⟩,v,w,
    by simpa [squareClass,or_assoc] using ev⟩

end Octahedral.Seven
