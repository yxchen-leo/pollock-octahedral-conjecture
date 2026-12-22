import GridNormalize

/-!
One arm of a frame. Its anchor is a genuine root at precision 3^19.
The cap can be coarser than the root prefix. The two congruences at
the cap suffice for every test made further down this arm.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


structure Arm (S X E cap K r Y p : ℕ) : Prop where
  depth : ∃ k : ℕ, K=3^k
  limit : ∃ j : ℕ, cap=3^j ∧ j≤5
  anchor : ∃ ρ H P : ℕ, IsRoot P H E ρ ∧
    P*(33554432*S)^2 ≡ 1 [MOD modulus3] ∧ H*(33554432*S) ≡ X [MOD modulus3] ∧
    ρ%(3*K)=r ∧ P ≡ p [MOD cap] ∧ H ≡ ρ+Y [MOD cap]

theorem digit (a : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ t : ℕ, t<3 ∧ a%(m*3) = a%m+m*t := by
  let x := a%(m*3)
  have lt : x < m*3 := Nat.mod_lt _ (by positivity)
  have h : x/m < 3 := (Nat.div_lt_iff_lt_mul hm).mpr (by rw [mul_comm]; exact lt)
  refine ⟨x/m,h,?_⟩
  have ex : x%m=a%m := Nat.mod_mul_right_mod ..
  rw [← ex,Nat.mod_add_div]

theorem arm_next {S X E cap K r Y p : ℕ} (h : Arm S X E cap K r Y p) :
    ∃ i : ℕ, i < 3 ∧ Arm S X E cap (K*3) (r+K*3*i) Y p := by
  obtain ⟨k,hk⟩ := h.depth
  obtain ⟨ρ,H,P,hr,hi,hx,er,hp,hy⟩ := h.anchor
  have hm : 0 < 3*K := by rw [hk]; positivity
  obtain ⟨i,lt,e⟩ := digit ρ hm
  refine ⟨i,lt,⟨k+1,by rw [hk,pow_succ]⟩,h.limit,ρ,H,P,hr,hi,hx,?_,hp,hy⟩
  rw [← mul_assoc,e,er,mul_comm 3]

private theorem quotient_digits {k b l : ℕ} (le : 3^b ≤ (3:ℕ)^k) (lt : 3^k/3^b ≤ (3:ℕ)^l) :
    ∃ j : ℕ, j ≤ l ∧ 3^k/3^b = (3:ℕ)^j ∧ 3^k = (3:ℕ)^b*3^j := by
  have hbk : b ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp le
  have e : 3^k = (3:ℕ)^b*3^(k-b) := by rw [← pow_add,Nat.add_sub_of_le hbk]
  have g : 3^k/3^b = (3:ℕ)^(k-b) := by
    conv_lhs => rw [e]
    exact Nat.mul_div_cancel_left _ (by positivity)
  rw [g] at lt
  exact ⟨k-b,(Nat.pow_le_pow_iff_right (by decide : 1<3)).mp lt,g,e⟩

private theorem quotient_digit_spec {K r ρ n v q u : ℕ} (hq : 0<q) (hk : 0<K)
    (he : ρ%(3*K)=r) (hz : n+v*(3*K-r) ≡ 2*u*q [MOD 3*q]) :
    let t := (n+v*(3*K-r))/q
    n ≡ v*ρ+q*t [MOD 3*K] ∧ t ≡ 2*u [MOD 3] := by
  intro t
  have hr : r<3*K := he ▸ Nat.mod_lt _ (by positivity)
  have hd : q ∣ n+v*(3*K-r) := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (hz.of_dvd (dvd_mul_left q 3)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left q _))
  have qt : q*t=n+v*(3*K-r) := Nat.mul_div_cancel' hd
  constructor
  · have hv := ((Nat.mod_modEq ρ (3*K)).mul_left v).add_right (q*t)
    rw [he] at hv
    refine Nat.ModEq.trans ?_ hv
    rw [qt,show v*r+(n+v*(3*K-r))=n+v*(3*K) by
      rw [← add_assoc,add_comm (v*r),add_assoc,← mul_add,Nat.add_sub_of_le hr.le]]
    simpa only [add_zero] using ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (3*K) v)).add_left n).symm
  · apply Nat.ModEq.mul_left_cancel' hq.ne'
    rw [qt,mul_comm q 3,mul_comm q]
    exact hz

theorem arm_pass {S X E cap K r Y p wd m : ℕ}
    (h : Arm S X E cap K r Y p) (a : Admitted wd) (ok : test3 wd cap K r Y p m) :
    ∃ j : ℕ, j ≤ 5 ∧ (chosen wd).three.testBit (start 3 j + m%3^j) ∧
    Pass (chosen wd).f (qi wd) (nj wd) (vi wd) (wi wd*S) X E
      (3*qi wd*3^j) (m*(33554432*S)^2) := by
  obtain ⟨k,hk⟩ := h.depth
  obtain ⟨l,hc,lh⟩ := h.limit
  obtain ⟨ρ,H,P,hr,hi,hx,er,hp,hy⟩ := h.anchor
  simp only [test3,one_shift,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,hit⟩,last⟩ := ok
  obtain ⟨j,hj,ed,eq⟩ := quotient_digits (k:=k) (b:=bex wd) (l:=l)
    (by rw [← hk]; exact h1) (by rw [← hk,← hc]; exact h2)
  have h5 := hj.trans lh
  rw [← hk] at ed eq
  have g : 3^j ∣ cap := hc.symm ▸ Nat.pow_dvd_pow 3 hj
  have hmark : pick (item wd) (563+((K/qi wd) >>> 1)+m%(K/qi wd)) 1 = 1 := eq_test hit
  change K/qi wd=3^j at ed
  rw [ed] at hmark
  refine ⟨j,h5,triadic_mark a.toFields h5 hmark,?_⟩
  let U := tot (chosen wd).f
  let D := cubes (chosen wd).f
  let v := vi wd
  let q := qi wd
  let z := nj wd + v*(3*K-r)
  let t := z/q
  have hz : z ≡ 2*uSum wd*q [MOD 3*q] := eq_test h3
  rw [a.u] at hz
  obtain ⟨hn,ht⟩ := quotient_digit_spec (by unfold q qi; positivity : 0 < q)
    (show 0<K by rw [hk]; positivity) er hz
  have hm : 3*K ∣ modulus3 := by
    rw [eq,← pow_add,mul_comm,← pow_succ]
    exact Nat.pow_dvd_pow 3 (show bex wd+j+1≤19 by have := a.triadic; omega)
  have es : v*(wi wd*S) = 33554432*S := by
    rw [← mul_assoc,mul_comm v,scale_eq a.dyadic]
  rw [← es] at hi hx ⊢
  refine undo_three eq hm ((show Nat.Coprime 2 3 by decide).pow_left _ |>.pow_right _)
    hi hx hr hn ht (hp.of_dvd g) (hy.of_dvd g) ?_
  rcases last with z0|hh
  · have e0 : K / qi wd = 1 := eq_test z0
    rw [← ed,e0,mul_one]
    exact test_precision_zero ht v q p Y m
  · have b : v*v*(t*p+6*t*Y*Y)+2*q*q*t*t*t ≡
        v*v*(2*uSum wd*p+12*m)+6*v*q*t*t*Y+4*q*q*dSum wd [MOD 3*(K/qi wd)] :=
      eq_test hh
    rw [ed,a.u,a.d] at b
    exact b

end Octahedral.Grid
