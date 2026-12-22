import QuaternionOrder

/-!
A strict remainder bound in the two quaternion orders. A corner of the
four-dimensional cube has norm m². That tie is impossible here since
the original norm is not divisible by m². In an Eisenstein pair, first
round the second component and then the shifted first component.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Octahedral.Rotation

theorem near (x s : ℤ) {m : ℤ} (hm : 0 < m) :
    ∃ a : ℤ, (2*(x-m*a)+s)^2 ≤ m^2 := by
  let a := (2*x+s+m)/(2*m)
  have h2 : 0 < 2*m := by omega
  have hlo := Int.emod_nonneg (2*x+s+m) h2.ne'
  have hhi := Int.emod_lt_of_pos (2*x+s+m) h2
  have he : (2*x+s+m)%(2*m)+2*m*a = 2*x+s+m := Int.emod_add_mul_ediv _ _
  have h : -m ≤ 2*(x-m*a)+s ∧ 2*(x-m*a)+s ≤ m := by
    rw [show 2*(x-m*a)+s = (2*x+s+m)%(2*m)-m by linear_combination -he]
    omega
  exact ⟨a,by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]⟩

theorem norm_pos {t m : ℤ} (ht : t = 0 ∨ t = 1) {x : V}
    (hn : ¬m^2 ∣ N t x) (l : V) : 0 < N t (sub x (scale m l)) := by
  let r := sub x (scale m l)
  have hr : r.a ≠ 0 ∨ r.b ≠ 0 ∨ r.c ≠ 0 ∨ r.d ≠ 0 := by
    by_contra h
    push Not at h
    have he : x = scale m l := by
      simp only [r,sub,sub_eq_zero] at h
      exact V.ext h.1 h.2.1 h.2.2.1 h.2.2.2
    exact hn ⟨N t l,by rw [he,norm_scale]⟩
  change 0 < N t r
  unfold N
  rcases ht with rfl|rfl <;> rcases hr with h|h|h|h <;>
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg (r.a+r.b),sq_nonneg (r.c+r.d)]

theorem diff_sq {m x a : ℤ} (e : (2*(x-m*a))^2 = m^2) :
    m^2 ∣ x^2-(x-m*a)^2 := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with h|h
  · exact ⟨a^2+a,by linear_combination m*a*h⟩
  · exact ⟨a^2-a,by linear_combination m*a*h⟩

theorem short_gauss {m : ℤ} (hm : 0 < m) (x : V) (hn : ¬m^2 ∣ N 0 x) :
    ∃ l : V, N 0 (sub x (scale m l)) < m^2 := by
  obtain ⟨a,ha⟩ := near x.a 0 hm
  obtain ⟨b,hb⟩ := near x.b 0 hm
  obtain ⟨c,hc⟩ := near x.c 0 hm
  obtain ⟨d,hd⟩ := near x.d 0 hm
  simp only [add_zero] at ha hb hc hd
  refine ⟨⟨a,b,c,d⟩,?_⟩
  by_contra! h
  simp only [N,sub,scale,zero_mul,add_zero] at h
  obtain ⟨A,B,C,D⟩ :
      (2*(x.a-m*a))^2 = m^2 ∧ (2*(x.b-m*b))^2 = m^2 ∧
      (2*(x.c-m*c))^2 = m^2 ∧ (2*(x.d-m*d))^2 = m^2 := by
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  have e : (x.a-m*a)^2+(x.b-m*b)^2+((x.c-m*c)^2+(x.d-m*d)^2) = m^2 := by linarith
  have h' := dvd_add (dvd_add (diff_sq A) (diff_sq B)) (dvd_add (diff_sq C) (diff_sq D))
  apply hn
  convert dvd_add h' (dvd_refl (m^2)) using 1 <;> try rfl
  unfold N
  rw [← e]
  ring

theorem short_hex {m : ℤ} (hm : 0 < m) (x : V) :
    ∃ l : V, N 1 (sub x (scale m l)) < m^2 := by
  obtain ⟨b,hb⟩ := near x.b 0 hm
  obtain ⟨a,ha⟩ := near x.a (x.b-m*b) hm
  obtain ⟨d,hd⟩ := near x.d 0 hm
  obtain ⟨c,hc⟩ := near x.c (x.d-m*d) hm
  refine ⟨⟨a,b,c,d⟩,?_⟩
  simp only [N,sub,scale]
  linarith [sq_pos_of_pos hm]

theorem short {t m : ℤ} (ht : t = 0 ∨ t = 1) (hm : 0 < m) (x : V)
    (hn : ¬m^2 ∣ N t x) :
    ∃ l : V, 0 < N t (sub x (scale m l)) ∧ N t (sub x (scale m l)) < m^2 := by
  obtain ⟨l,h⟩ : ∃ l : V, N t (sub x (scale m l)) < m^2 := by
    rcases ht with rfl|rfl
    · exact short_gauss hm x hn
    · exact short_hex hm x
  exact ⟨l,norm_pos ht hn l,h⟩

end Octahedral.Rotation
