import DirectRational
import DirectIntegral

/-! Section 6 over the rationals. LocalClass p i x u means x-u lies in
    p^i times ℤ localized at p. We use it only for p = 2, 3 or 5. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Octahedral.Paper

open Direct

/-- Local congruence for rational numbers. We clear a denominator
coprime to the prime before reducing modulo its power. -/
def LocalClass (p : ℤ) (i : ℕ) (x : ℚ) (u : ℤ) : Prop :=
  ∃ v a : ℤ, IsCoprime v p ∧ v ≠ 0 ∧ (v : ℚ) * (x-u) = p^i*a

theorem local_class_iff {p v a : ℤ} {x : ℚ} (cp : IsCoprime v p)
    (nv : v ≠ 0) (hx : (v : ℚ)*x = a) (i : ℕ) (u : ℤ) :
    LocalClass p i x u ↔ a ≡ v*u [ZMOD p^i] := by
  rw [Int.modEq_comm,Int.modEq_iff_dvd]
  constructor
  · rintro ⟨w,r,cw,_,hr⟩
    apply cw.symm.pow_left.dvd_of_dvd_mul_left
    refine ⟨v*r, ?_⟩
    apply Int.cast_injective (α:=ℚ)
    push_cast
    linear_combination (v:ℚ) * hr - (w:ℚ) * hx
  · rintro ⟨r,hr⟩
    refine ⟨v,r,cp,nv,?_⟩
    rw [mul_sub,hx]
    exact_mod_cast hr

/-- The localization definition agrees with reducing the numerator and
denominator of the normalized rational. -/
theorem reduced_class (p i : ℕ) (x : ℚ) (u : ℤ) :
    LocalClass p i x u ↔ x.den.Coprime p ∧ x.num ≡ x.den*u [ZMOD (p:ℤ)^i] := by
  have hd : (x.den:ℤ) ≠ 0 := by exact_mod_cast x.den_nz
  have hu : ((x.den:ℤ) : ℚ)*x = x.num := by simp
  constructor
  · intro h
    have cp : IsCoprime (x.den:ℤ) p := by
      obtain ⟨v,a,c,nv,hv⟩ := h
      apply c.of_isCoprime_of_dvd_left
      have he : x = Rat.divInt (v*u+(p:ℤ)^i*a) v := by
        rw [Rat.divInt_eq_div,eq_div_iff (Int.cast_ne_zero.mpr nv)]
        push_cast at hv ⊢
        linarith only [hv]
      rw [he]
      exact Rat.den_dvd ..
    exact ⟨Nat.isCoprime_iff_coprime.mp cp, (local_class_iff cp hd hu i u).mp h⟩
  · rintro ⟨cp,h⟩
    exact (local_class_iff cp.isCoprime hd hu i u).mpr h

/-- Removing a unit from the denominator does not change a zero test. -/
theorem local_three {m : ℚ} {k S : ℤ} {b : ℕ}
    (hm : (3:ℚ)^b * m = k) (cp : IsCoprime S 3) (nz : S ≠ 0) :
    LocalClass 3 b (3^b*m/(S:ℚ)^2) 0 ↔ ∃ z : ℤ, m = z := by
  have eq : ((S^2:ℤ) : ℚ)*(3^b*m/(S:ℚ)^2) = k := by
    rw [Int.cast_pow, mul_div_cancel₀ _ (by exact pow_ne_zero 2 (Int.cast_ne_zero.mpr nz)),hm]
  rw [local_class_iff cp.pow_left (pow_ne_zero 2 nz) eq, mul_zero, Int.modEq_zero_iff_dvd]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z, mul_left_cancel₀ (by positivity : (3:ℚ)^b ≠ 0) ?_⟩
    rw [hm,hz]
    push_cast
    rfl
  · rintro ⟨z,rfl⟩
    refine ⟨z, ?_⟩
    exact_mod_cast hm.symm

theorem scale_divisors {b d : ℕ} (hb : b ≤ 13) (hd : d ≤ 25) (j : ℕ) :
    2^25*3^b/2^d = 2^(25-d)*3^b ∧ 2^25*j/2^d = 2^(25-d)*j ∧
    2^25*3^b/2^d ∣ 53496602689536 ∧ 0 < 2^25*3^b/2^d := by
  have fac : ∀ m : ℕ, 2^25*m/2^d = 2^(25-d)*m := by
    intro m
    rw [show 2^25 = (2:ℕ)^(25-d)*2^d by rw [← pow_add,Nat.sub_add_cancel hd],
      mul_right_comm,Nat.mul_div_cancel _ (by positivity)]
  refine ⟨fac _, fac j, ?_, by rw [fac]; positivity⟩
  rw [fac,show (53496602689536:ℕ) = 2^25*3^13 by decide]
  exact mul_dvd_mul (Nat.pow_dvd_pow 2 (Nat.sub_le 25 d)) (Nat.pow_dvd_pow 3 hb)

/-- Integer division by four precedes passage to a residue ring. -/
theorem dyadic_quotient {j A U q : ℤ} (h : j*A ≡ 2*U*q [ZMOD 4]) (i : ℕ) (u : ℤ) :
    j*A ≡ (2*U+12*u)*q [ZMOD 4*2^i] ↔
    (j*A-2*U*q)/4 ≡ 3*q*u [ZMOD 2^i] := by
  have hd := Int.mul_ediv_cancel' h.symm.dvd
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd,
    ← mul_dvd_mul_iff_left (b:=2^i) (by decide : (4:ℤ) ≠ 0), mul_sub 4, hd]
  ring_nf

/-- The inverse factor in Section 6, including precision zero. -/
theorem dyadic_inverse {j A U : ℤ} {b : ℕ}
    (h : j*A ≡ 2*U*3^b [ZMOD 4]) (i : ℕ) (u : ℤ) :
    j*A ≡ (2*U+12*u)*3^b [ZMOD 4*2^i] ↔
    (u : ZMod (2^i)) =
      (((j*A-2*U*3^b)/4 : ℤ) : ZMod (2^i)) * (3*3^b : ZMod (2^i))⁻¹ := by
  have unit : IsUnit (3*3^b : ZMod (2^i)) := by
    have c : Nat.Coprime 3 2 := by decide
    simpa using (ZMod.isUnit_iff_coprime (3*3^b) (2^i)).mpr
      ((c.mul_left (c.pow_left b)).pow_right i)
  rw [dyadic_quotient h, ← show ((2^i : ℕ) : ℤ) = 2^i by push_cast; rfl,
    ← ZMod.intCast_eq_intCast_iff]
  push_cast
  constructor
  · intro e
    rw [e, mul_comm _ (u : ZMod (2^i)), mul_assoc, ZMod.mul_inv_of_unit _ unit, mul_one]
  · intro e
    rw [mul_comm _ (u : ZMod (2^i)), e, mul_assoc _ _ (3*3^b : ZMod (2^i)),
      ZMod.inv_mul_of_unit _ unit, mul_one]

theorem dyadic_target {j A U r : ℤ} {b i : ℕ} {m : ℚ}
    (base : j*A ≡ 2*U*3^b [ZMOD 4])
    (drop : r ≡ j*A-2*U*3^b [ZMOD 4*2^i])
    (hr : 12*3^b*m = r) (u : ℤ) :
    LocalClass 2 i m u ↔ (u : ZMod (2^i)) =
      (((j*A-2*U*3^b)/4 : ℤ) : ZMod (2^i)) * (3*3^b : ZMod (2^i))⁻¹ := by
  let a := (j*A-2*U*3^b)/4
  have ha : 4*a = j*A-2*U*3^b := Int.mul_ediv_cancel' base.symm.dvd
  obtain ⟨k,hk⟩ := drop.symm.dvd
  have hr' : r = 4*(a+2^i*k) := by linarith only [ha,hk]
  have hx : ((3*3^b:ℤ) : ℚ)*m = ((a+2^i*k : ℤ) : ℚ) := by
    rw [hr'] at hr
    push_cast at hr ⊢
    linarith only [hr]
  have cp : IsCoprime (3:ℤ) 2 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  rw [local_class_iff (cp.mul_left cp.pow_left) (by positivity) hx,
    ← dyadic_inverse base, dyadic_quotient base]
  have c : a + 2^i*k ≡ a [ZMOD 2^i] := by
    simpa only [add_zero] using
      (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right ((2:ℤ)^i) k)).add_left a
  exact ⟨fun z => c.symm.trans z, fun z => c.trans z⟩

/-- The right hand side of (6.4) in integers. -/
def raw (x e j W v q U D : ℤ) :=
  -24*v*e + j*(6*x^2+1) - 2*U*q - 6*x*j^2*W + (2*j^3-4*D*q^3)*W^2

theorem cast_raw (x e j W v q U D : ℤ) :
    ((raw x e j W v q U D : ℤ) : ℚ) = Direct.direct x e j W v q U D := by
  unfold raw Direct.direct
  push_cast
  rfl

theorem drop_mod {s j U i d : ℕ} (h : j ≡ 2*U [MOD 4]) (hs : 2 ∣ s)
    (hd : d ≤ 25) (hi : i ≤ 1+d) (hj : i ≤ 27-d) (x e b D : ℕ) :
    raw x e j (2^(25-d)*s) (2^d) (3^b) U D ≡
      (j:ℤ)*(6*(x:ℤ)^2+1)-2*U*3^b [ZMOD 4*2^i] := by
  have h₁ : 2^i ∣ 2*2^d := by rw [mul_comm, ← pow_succ]; exact Nat.pow_dvd_pow 2 (by omega)
  have h₂ : 2^i ∣ 4*2^(25-d) := by
    rw [show 4 = 2^2 by decide, ← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨a,c,g,k⟩ := Grid.drop_terms (X:=x) (E:=e) (D:=D*(3^b)^3)
    hs (Direct.base_even x b h).1 h₁ h₂
  have z := (a.add c).add k
  have pos := Int.natCast_dvd_natCast.mpr z
  have neg := Int.natCast_dvd_natCast.mpr g
  push_cast at pos neg
  rw [Int.modEq_iff_dvd, raw]
  convert pos.sub neg using 1
  · rfl
  ring

theorem four_reduction {s j U d : ℕ} (h : j ≡ 2*U [MOD 4]) (hs : 2 ∣ s)
    (hd : d ≤ 25) (x e b D : ℕ) :
    ∃ k : ℤ, raw x e j (2^(25-d)*s) (2^d) (3^b) U D = 4*k := by
  have base := Int.natCast_modEq_iff.mpr (Direct.base_even x b h).2
  push_cast at base
  have drop := drop_mod (i:=0) h hs hd (by omega) (by omega) x e b D
  rw [pow_zero,mul_one] at drop
  exact drop.dvd_iff.mpr base.symm.dvd

theorem aux_integral_product {W q : ℤ} (hw : W ≠ 0) (hq : q ≠ 0)
    (x e j v f g l : ℤ) :
    ∃ z : ℤ, ((4*W:ℤ) : ℚ) * (q * aux x e j W v q f g l) = z := by
  refine ⟨signedP x-8*(W*v)*e-signedP (x-j*W)-
    2*(signedP (f*q*W)+signedP (g*q*W)+signedP (l*q*W)),?_⟩
  unfold aux
  push_cast
  simp only [← signed_Pq]
  push_cast
  have hW : (W:ℚ) ≠ 0 := by exact_mod_cast hw
  have hQ : (q:ℚ) ≠ 0 := by exact_mod_cast hq
  field_simp

private theorem clear_coprime {a b : ℤ} {x : ℚ} (cp : IsCoprime a b)
    (h : ∃ z : ℤ, (a:ℚ)*x = z) (k : ∃ z : ℤ, (b:ℚ)*x = z) :
    ∃ z : ℤ, x = z := by
  obtain ⟨r,s,e⟩ := cp
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  refine ⟨r*u+s*v,?_⟩
  have he := congrArg (fun i : ℤ => (i:ℚ)) e
  push_cast at he ⊢
  linear_combination (r:ℚ) * hu + (s:ℚ) * hv - x * he

/-- The only possible denominator left for the auxiliary target divides q. -/
theorem aux_clear {s j d : ℕ} (x e b f g l : ℕ)
    (h : j ≡ 2*(f+g+l) [MOD 4]) (hs : 2 ∣ s)
    (ns : s ≠ 0) (cs : s.Coprime 3) (hd : d ≤ 25) :
    ∃ k : ℤ, (3:ℚ)^b * aux x e j (2^(25-d)*s) (2^d) (3^b) f g l = k := by
  let W : ℤ := 2^(25-d)*s
  have cp : IsCoprime (4*W) 3 := by
    have h₂ : IsCoprime (2:ℤ) 3 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
    have h₄ : IsCoprime (4:ℤ) 3 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
    exact h₄.mul_left (h₂.pow_left.mul_left (by exact_mod_cast cs.isCoprime))
  have hw : W ≠ 0 := by unfold W; positivity
  have hq : (3:ℤ)^b ≠ 0 := by positivity
  apply clear_coprime cp
  · simpa only [W, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_pow]
      using aux_integral_product hw hq x e j (2^d) f g l
  · obtain ⟨k,hk⟩ := four_reduction h hs hd x e b (f^3+g^3+l^3)
    refine ⟨k,?_⟩
    have a := congrArg (fun z : ℤ => (z:ℚ)) hk
    simp only [cast_raw] at a
    push_cast at a ⊢
    rw [← direct_formula (by positivity) (by positivity)] at a
    linarith only [a]

/-- In reduced form the positive denominator divides 3^b. -/
theorem aux_den {s j d : ℕ} (x e b f g l : ℕ)
    (h : j ≡ 2*(f+g+l) [MOD 4]) (hs : 2 ∣ s)
    (ns : s ≠ 0) (cs : s.Coprime 3) (hd : d ≤ 25) :
    (aux x e j (2^(25-d)*s) (2^d) (3^b) f g l).den ∣ 3^b := by
  obtain ⟨z,hz⟩ := aux_clear x e b f g l h hs ns cs hd
  have he : aux x e j (2^(25-d)*s) (2^d) (3^b) f g l = Rat.divInt z (3^b) := by
    rw [Rat.divInt_eq_div,eq_div_iff (by positivity),mul_comm]
    push_cast
    exact hz
  rw [he, ← Int.natCast_dvd_natCast, Int.natCast_pow]
  exact Rat.den_dvd ..

/-- Equation (6.5), applied to the original (possibly negative and
nonintegral) auxiliary quotient. -/
theorem aux_two {s j d i : ℕ} (x e b f g l : ℕ)
    (h : j ≡ 2*(f+g+l) [MOD 4]) (hs : 2 ∣ s) (ns : s ≠ 0) (hd : d ≤ 25)
    (hi : i ≤ 1+d) (hj : i ≤ 27-d) (u : ℤ) :
    LocalClass 2 i (aux x e j (2^(25-d)*s) (2^d) (3^b) f g l) u ↔
    (u : ZMod (2^i)) = ((((j:ℤ)*(6*(x:ℤ)^2+1)-2*↑(f+g+l)*3^b)/4 : ℤ) :
      ZMod (2^i)) * (3*3^b : ZMod (2^i))⁻¹ := by
  have base := Int.natCast_modEq_iff.mpr (base_even x b h).2
  have drop := drop_mod h hs hd hi hj x e b (f^3+g^3+l^3)
  push_cast at base drop ⊢
  refine dyadic_target base drop ?_ u
  rw [cast_raw]
  push_cast
  exact direct_formula (by positivity) (by positivity) ..

/-- Equation (6.7). T is integral at three and the divisibility
condition is equivalent to global integrality of the target. -/
theorem aux_three {s j d : ℕ} (x e b f g l : ℕ)
    (h : j ≡ 2*(f+g+l) [MOD 4]) (hs : 2 ∣ s)
    (ns : s ≠ 0) (cs : s.Coprime 3) (hd : d ≤ 25) :
    let S := (2:ℚ)^25*s
    let m := aux x e j (2^(25-d)*s) (2^d) (3^b) f g l
    let T := 3^b*m/S^2
    LocalClass 3 0 T 0 ∧ (LocalClass 3 b T 0 ↔ ∃ z : ℤ, m = z) := by
  intro S m T
  obtain ⟨k,hk⟩ := aux_clear x e b f g l h hs ns cs hd
  have cp : IsCoprime ((2:ℤ)^25*s) 3 :=
    (IsCoprime.pow_left (Int.isCoprime_iff_gcd_eq_one.mpr (by decide : Int.gcd 2 3 = 1))).mul_left
      (by exact_mod_cast cs.isCoprime)
  have nz : (2:ℤ)^25*s ≠ 0 := by positivity
  have test := local_three hk cp nz
  push_cast at test
  refine ⟨⟨_,k,cp.pow_left (m:=2),pow_ne_zero 2 nz,?_⟩,test⟩
  unfold T S m
  push_cast
  rw [sub_zero,pow_zero,one_mul,show (2:ℚ)^25 = 33554432 by norm_num,
    mul_div_cancel₀ _ (by positivity),hk]

/-- The congruences used by the direct traversal recover all three
rational parameters. The factor 3 in the modulus for G is essential. -/
theorem parameters_at {s x e L G H p i : ℕ} (co : Coordinates s x e L G H)
    (cp : Nat.Coprime (radius*s) p) (nz : s ≠ 0) (dp : 3*p^i ∣ modulus) :
    let S := ((radius*s : ℕ) : ℚ)
    LocalClass p i (-8*e/S^2) L ∧ LocalClass p i ((1/S^2-1)/3) G ∧
      LocalClass p i (x/S) H := by
  intro S
  let T : ℤ := ↑(radius*s)
  have cp' : IsCoprime T p := cp.isCoprime
  have nt : T ≠ 0 := by unfold T radius; positivity
  have nS : S ≠ 0 := by unfold S radius; positivity
  have ct : (T : ℚ) = S := by simp [S,T]
  have di : p^i ∣ modulus := dvd_trans (dvd_mul_left _ 3) dp
  have l := Int.natCast_modEq_iff.mpr (co.constant.of_dvd di)
  have g := Int.natCast_modEq_iff.mpr (co.inv.of_dvd dp)
  have a := Int.natCast_modEq_iff.mpr (co.linear.of_dvd di)
  push_cast at l g a
  rw [show (radius:ℤ)*s = T by exact (Nat.cast_mul _ _).symm] at l g a
  obtain ⟨r,hr⟩ := l.dvd
  obtain ⟨t,ht⟩ := g.dvd
  obtain ⟨z,hz⟩ := a.dvd
  refine ⟨⟨_,r,cp'.pow_left (m:=2),pow_ne_zero 2 nt,?_⟩,
    ⟨_,t,cp'.pow_left (m:=2),pow_ne_zero 2 nt,?_⟩,⟨_,z,cp',nt,?_⟩⟩
  · rw [Int.cast_pow, ct, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 nS)]
    have hr' := congrArg (fun a : ℤ => (a:ℚ)) hr
    push_cast at hr' ⊢
    rw [ct] at hr'
    linarith only [hr']
  · rw [Int.cast_pow, ct, mul_sub, ← mul_div_assoc, mul_sub,
      mul_div_cancel₀ _ (pow_ne_zero 2 nS)]
    have ht' := congrArg (fun a : ℤ => (a:ℚ)) ht
    push_cast at ht' ⊢
    rw [ct] at ht'
    linarith only [ht']
  · rw [ct,mul_sub,mul_div_cancel₀ _ nS]
    have hz' := congrArg (fun a : ℤ => (a:ℚ)) hz
    push_cast at hz' ⊢
    rw [ct] at hz'
    linarith only [hz']

/-- The same three integers represent the rational coordinates at both
odd primes, to the full precisions used by the direct search. -/
theorem state_parameters {s : ℕ} (h3 : s%3 ≠ 0) (h5 : s%5 ≠ 0) (x e : ℕ) :
    let S := ((radius*s : ℕ) : ℚ)
    ∃ L G H : ℕ, Coordinates s x e L G H ∧ G%5 < 2 ∧
      ∀ p i : ℕ, (p = 3 ∧ i ≤ 18) ∨ (p = 5 ∧ i ≤ 1) →
        LocalClass p i (-8*e/S^2) L ∧ LocalClass p i ((1/S^2-1)/3) G ∧
        LocalClass p i (x/S) H := by
  obtain ⟨L,G,H,co⟩ := coordinates h3 h5 x e
  refine ⟨L,G,H,co,co.atFive,?_⟩
  have ns : s ≠ 0 := by omega
  rintro p i (⟨rfl,h⟩ | ⟨rfl,h⟩)
  · exact parameters_at co co.cp3 ns (dvd_trans (mul_dvd_mul_left _ (Nat.pow_dvd_pow 3 h))
      (by decide : 3*3^18 ∣ modulus))
  · exact parameters_at co co.cp5 ns (dvd_trans (mul_dvd_mul_left _ (Nat.pow_dvd_pow 5 h))
      (by decide : 3*5^1 ∣ modulus))

end Octahedral.Paper
