import SmallMatrix

/-!
Finite marker tests for the constructed Gram matrices. When q divides s
we use the trailing minor, checking every possible residue compatible with
r t times that minor being l modulo q. Otherwise the leading minor suffices.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Mordell

def period (D : ℕ) : ℕ := if D = 3 then 24 else if D = 10 then 80 else 240

def wanted (q : ℕ) (z : ℤ) : Bool :=
  if q == 3 then z == 1 else z == 2 || z == 3

def tag (q s r l i u : ℕ) : Bool :=
  wanted q (((s:ℤ)*u)%q) ||
  (s%q == 0 && (List.range q).all (fun z =>
    !((((r:ℤ)*i)*z)%q == (l:ℤ)%q) || wanted q z))

def markers (D s r l i u : ℕ) : Bool :=
  (if D == 10 then decide ((s*r*i)%2 = 1 ∨ (u+s)%(2*r) ≠ 0)
   else tag 3 s r l i u) &&
  (D == 3 || tag 5 s r l i u)

theorem tag_sound {q s r l i u t p : ℕ} (hq : 0 < q)
    (h : tag q s r l i u) (ht : i ≡ t [MOD q]) (hp : u ≡ p [MOD q])
    {a b c : ℤ} (ha : a*r*t = p+(s:ℤ)) (hc : c*p = l+(r:ℤ)*t*b^2) :
    ∃ x y, wanted q (minor (matrix s r t a b c) x y % q) = true := by
  simp only [tag,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  rcases h with h|⟨hs,h⟩
  · refine ⟨e₁,e₂,?_⟩
    have hu := (Int.natCast_modEq_iff.mpr hp).mul_left (s:ℤ)
    unfold Int.ModEq at hu
    rwa [first_minor ha,← hu]
  let z := minor (matrix s r t a b c) e₂ e₃
  have hEq : (r:ℤ)*t*z = (l:ℤ)+s*c := last_minor ha hc
  have hq' : 0 < (q:ℤ) := by omega
  have hn := Int.emod_nonneg z hq'.ne'
  have hlt := Int.emod_lt_of_pos z hq'
  have hz := h (z%q).toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg hn] at hz
  have e : (r:ℤ)*i*(z%q) ≡ (l:ℤ) [ZMOD (q:ℤ)] := by
    apply (((Int.natCast_modEq_iff.mpr ht).mul_left (r:ℤ)).mul (Int.mod_modEq z q)).trans
    rw [hEq]
    have hs' := Int.natCast_modEq_iff.mpr (show s ≡ 0 [MOD q] from hs)
    simpa using ((hs'.mul_right c).add_left (l:ℤ))
  unfold Int.ModEq at e
  refine ⟨e₂,e₃,?_⟩
  simpa [e] using hz

theorem mark_two {s r t i u p : ℕ} (ht : i ≡ t [MOD 2]) (hp : u ≡ p [MOD 2*r])
    (h : (s*r*i)%2 = 1 ∨ (u+s)%(2*r) ≠ 0)
    {a : ℤ} (ha : a*r*t = p+(s:ℤ)) (b c : ℤ) :
    ∃ v, value (matrix s r t a b c) v % 2 = 1 := by
  rcases h with h|h
  · have e : (s*r*t)%2 = 1 := Eq.trans (ht.mul_left (s*r)).symm h
    refine ⟨e₁,?_⟩
    simpa [matrix,value,e₁,bi] using congrArg (Nat.cast (R:=ℤ)) e
  · have h0 : ¬ (2*r:ℕ) ∣ p+s := by
      intro he
      exact h (Eq.trans (hp.add_right s) (Nat.mod_eq_zero_of_dvd he))
    have h1 : a%2 = 1 := by
      by_contra! hn
      obtain ⟨k,hk⟩ := Int.dvd_iff_emod_eq_zero.mpr (show a%2 = 0 by omega)
      apply h0
      have he : (2*(r:ℤ)) ∣ p+(s:ℤ) := ⟨k*t,by rw [← ha,hk]; ring⟩
      exact_mod_cast he
    exact ⟨e₂,by simpa [matrix,value,e₂,bi] using h1⟩

theorem markers_sound {D s r l t u p : ℕ} (hd : Domain D)
    (hr : r = 1 ∨ r = 2) (h : markers D s r l (t%period D) u)
    (hp : u ≡ p [MOD period D]) {a b c : ℤ}
    (ha : a*r*t = p+(s:ℤ)) (hc : c*p = l+(r:ℤ)*t*b^2) :
    Mark D (matrix s r t a b c) := by
  unfold markers at h
  rw [Bool.and_eq_true] at h
  have ht := Nat.mod_modEq t (period D)
  constructor
  · intro he
    have he' : D = 10 := by omega
    subst D
    have h0 : 2*r ∣ period 10 := by rcases hr with rfl|rfl <;> decide
    exact mark_two (ht.of_dvd (by decide)) (hp.of_dvd h0)
      (by simpa using h.1) ha b c
  · intro he
    have he' : D ≠ 10 := by omega
    have h0 : 3 ∣ period D := by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide
    have h3 : tag 3 s r l (t%period D) u := by simpa [he'] using h.1
    obtain ⟨x,y,hxy⟩ := tag_sound (by decide) h3 (ht.of_dvd h0) (hp.of_dvd h0) ha hc
    exact ⟨x,y,by simpa [wanted] using hxy⟩
  · intro he
    have he' : D ≠ 3 := by omega
    have h0 : 5 ∣ period D := by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide
    have h5 : tag 5 s r l (t%period D) u := by simpa [he'] using h.2
    obtain ⟨x,y,hxy⟩ := tag_sound (by decide) h5 (ht.of_dvd h0) (hp.of_dvd h0) ha hc
    exact ⟨x,y,by simpa [wanted] using hxy⟩

end Octahedral.Mordell
