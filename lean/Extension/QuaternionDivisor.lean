import QuaternionShort

/-!
Existence of a prime-norm right divisor in the two orders. Only the prime
case is needed. The initial vector has norm strictly between 0 and p².
The recursion keeps the right-divisibility equation exact over ℤ.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Octahedral.Rotation

theorem descend_norm {t m p : ℤ} {q : V} (hm : 0 < m) (l : V) (h : N t q = m*p) :
    m * N t (sub (real p) (mul t l q)) = N t (sub (star t q) (scale m l)) * p := by
  have h' := congrArg (N t) (desc_identity l h)
  rw [norm_mul, norm_scale,h] at h'
  apply mul_left_cancel₀ hm.ne'
  linear_combination -h'

theorem norm_multiple {p : ℕ} (hp : p.Prime) {m : ℤ} (hm : 1 < m) (hlt : m < p) :
    ¬m^2 ∣ m * (p:ℤ) := by
  rw [sq]
  intro hd
  have h := Int.dvd_of_mul_dvd_mul_left (show m ≠ 0 by omega) hd
  have hh : m.toNat ∣ p := by
    have he : (m.toNat : ℤ) ∣ p := by rwa [Int.toNat_of_nonneg (by omega)]
    exact_mod_cast he
  rcases (Nat.dvd_prime hp).mp hh with h|h <;> omega

theorem divisor_descent {t : ℤ} (ht : t = 0 ∨ t = 1) {p : ℕ} (hp : p.Prime)
    (X : V) (m : ℤ) (hm : 0 < m) (hlt : m < p)
    (q : V) (h : N t q = m*p) (r : Right t X p q) :
    ∃ w, N t w = p ∧ Right t X p w := by
  by_cases h1 : m = 1
  · exact ⟨q,by simpa [h1] using h,r⟩
  have hn : ¬m^2 ∣ N t (star t q) := by
    rw [norm_star,h]
    exact norm_multiple hp (by omega) hlt
  obtain ⟨l,hpos,hsmall⟩ := short ht hm _ hn
  let v := sub (real p) (mul t l q)
  have he := descend_norm hm l h
  have hd : (p:ℤ) ∣ m * N t v := by rw [show m * N t v = _ from he]; exact dvd_mul_left _ _
  have hpm : ¬(p:ℤ) ∣ m := fun d => (not_le.mpr hlt) (Int.le_of_dvd hm d)
  obtain ⟨k,hk⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd).resolve_left hpm
  have hnew : N t v = k*p := hk.trans (mul_comm _ _)
  have he' : m*k = N t (sub (star t q) (scale m l)) := by
    apply mul_right_cancel₀ (show (p:ℤ) ≠ 0 by omega)
    rw [_root_.mul_assoc,← hnew]
    exact he
  have hk0 : 0 < k := by
    rw [← he'] at hpos
    exact pos_of_mul_pos_right hpos hm.le
  have hkm : k < m := by
    rw [← he',sq] at hsmall
    exact lt_of_mul_lt_mul_left hsmall hm.le
  exact divisor_descent ht hp X k hk0 (by omega) v hnew (right_step r l)
termination_by m.toNat
decreasing_by omega

theorem divisor {t : ℤ} (ht : t = 0 ∨ t = 1) {p : ℕ} (hp : p.Prime)
    (X : V) (pos : 0 < N t X) (small : N t X < (p:ℤ)^2) (dv : (p:ℤ) ∣ N t X) :
    ∃ w, N t w = p ∧ Right t X p w := by
  obtain ⟨m,hm⟩ := dv
  rw [hm] at pos small
  have hm0 := pos_of_mul_pos_right pos (Int.natCast_nonneg p)
  have hm1 := lt_of_mul_lt_mul_left (show (p:ℤ)*m < (p:ℤ)*p by rwa [← sq]) (Int.natCast_nonneg p)
  refine divisor_descent ht hp X m hm0 hm1 X (hm.trans (mul_comm _ _)) ?_
  refine ⟨real m,?_⟩
  rw [mul_star,hm]
  ext <;> simp [real,scale]

end Octahedral.Rotation
