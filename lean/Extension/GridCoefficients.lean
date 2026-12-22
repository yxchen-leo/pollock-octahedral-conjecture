import GridArm

/-!
The two low symmetric coefficients of a ternary frame. One further
digit of the *sum* determines H. Its previous digits suffice in 6H².
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


def baseH (a b c : ℕ) := (a+b+c)/3
def baseP (a b c M : ℕ) :=
  (2*(a*b+b*c+c*a)+M*(6*M)-6*baseH a b c*baseH a b c)%M

private theorem sum_lift {a b c m i j k H : ℕ}
    (d : 3 ∣ a+b+c)
    (h : (a+m*3*i)+(b+m*3*j)+(c+m*3*k) ≡ 3*H [MOD 3*(m*3)]) :
    baseH a b c + m*((i+j+k)%3) ≡ H [MOD m*3] := by
  have e : 3*baseH a b c = a+b+c := Nat.mul_div_cancel' d
  apply Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
  have h' := (Nat.mod_modEq (i+j+k) 3).mul_left' m
  refine (((h'.add_left (baseH a b c)).mul_left' 3).trans ?_)
  rw [mul_add 3,e,show a+b+c+3*(m*(i+j+k))=
     (a+m*3*i)+(b+m*3*j)+(c+m*3*k) by ring]
  exact h

private theorem symm_lift {P H a b c m x : ℕ}
    (l : baseH a b c ≤ m*3)
    (h : baseH a b c + m*x ≡ H [MOD m*3])
    (q : 2*(a*b+b*c+c*a) ≡ P+6*H^2 [MOD m*3]) :
    P ≡ baseP a b c (m*3) [MOD m*3] := by
  let A := baseH a b c
  let M := m*3
  let z := 2*(a*b+b*c+c*a)
  have h0 : A ≡ H [MOD m] := by
    have hh : m*x ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
    exact (show A ≡ A+m*x [MOD m] by simpa only [add_zero] using (hh.add_left A).symm).trans
      (h.of_dvd (dvd_mul_right ..))
  have hh : 6*A*A ≡ 6*H^2 [MOD M] := by
    have t := ((h0.pow 2).mul_left 2).mul_right' 3
    change 2*A^2*3 ≡ 2*H^2*3 [MOD M] at t
    rwa [show 6*A*A = 2*A^2*3 by ring,show 6*H^2 = 2*H^2*3 by ring]
  have u : 6*A*A ≤ z+M*(6*M) := by
    have b : 6*A*A ≤ 6*M*M := Nat.mul_le_mul (Nat.mul_le_mul_left _ l) l
    rw [mul_comm M (6*M)]
    exact b.trans (Nat.le_add_left ..)
  refine Nat.ModEq.trans ?_ (Nat.mod_modEq (z+M*(6*M)-6*A*A) M).symm
  apply Nat.ModEq.add_right_cancel hh.symm
  rw [Nat.sub_add_cancel u]
  have hd : M*(6*M) ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
  exact q.symm.trans (by simpa only [add_zero] using (hd.add_left z).symm)

theorem frame_digits {S X E P H A B C m a b c i j k : ℕ}
    (g : Roots S X E P H A B C) (hm : 0 < m)
    (hm' : 3*(m*3) ∣ modulus3)
    (a0 : A%(m*3)=a) (b0 : B%(m*3)=b) (c0 : C%(m*3)=c)
    (a1 : A%(m*3*3)=a+m*3*i) (b1 : B%(m*3*3)=b+m*3*j)
    (c1 : C%(m*3*3)=c+m*3*k) :
    baseH a b c+m*((i+j+k)%3) ≡ H [MOD m*3] ∧
    P ≡ baseP a b c (m*3) [MOD m*3] := by
  let M := m*3
  have pos : 0<M := by unfold M; positivity
  have dd : M ∣ modulus3 := dvd_trans (dvd_mul_left M 3) hm'
  have ra : a ≡ A [MOD M] := a0 ▸ Nat.mod_modEq A (m*3)
  have rb : b ≡ B [MOD M] := b0 ▸ Nat.mod_modEq B (m*3)
  have rc : c ≡ C [MOD M] := c0 ▸ Nat.mod_modEq C (m*3)
  have div3 : 3 ∣ a+b+c := by
    have hh := ((ra.add rb).add rc).trans (g.sum.of_dvd dd)
    exact Nat.modEq_zero_iff_dvd.mp ((hh.of_dvd (dvd_mul_left 3 m)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 3 H)))
  have hs : baseH a b c+m*((i+j+k)%3) ≡ H [MOD m*3] := by
    apply sum_lift div3
    rw [← a1,← b1,← c1,mul_comm 3 (m*3)]
    exact (((Nat.mod_modEq ..).add (Nat.mod_modEq ..)).add (Nat.mod_modEq ..)).trans
      (g.sum.of_dvd (by rw [mul_comm (m*3) 3]; exact hm'))
  refine ⟨hs, symm_lift ?_ hs ?_⟩
  · have la : a < M := a0 ▸ Nat.mod_lt _ pos
    have lb : b < M := b0 ▸ Nat.mod_lt _ pos
    have lc : c < M := c0 ▸ Nat.mod_lt _ pos
    change (a+b+c)/3 ≤ M
    omega
  · refine ((((ra.mul rb).add (rb.mul rc)).add (rc.mul ra)).mul_left 2).trans ?_
    rw [show A*B+B*C+C*A=A*B+A*C+B*C by ring]
    exact g.quad.of_dvd dd

theorem frame_arm {S X E P H m M A a h p i : ℕ}
    (hu : P*(33554432*S)^2 ≡ 1 [MOD modulus3])
    (hx : H*(33554432*S) ≡ X [MOD modulus3])
    (hr : IsRoot P H E A)
    (hm : M=3^m) (lm : m≤5)
    (a0 : A%M=a) (a1 : A%(M*3)=a+M*i)
    (hh : h ≡ H [MOD M]) (hp : P ≡ p [MOD M]) :
    Arm S X E M M (a+M*i) ((h+M-a)%M) p := by
  refine ⟨⟨m,hm⟩,⟨m,hm,lm⟩,A,H,P,hr,hu,hx,by rw [mul_comm 3]; exact a1,hp,?_⟩
  have ra : a ≡ A [MOD M] := a0 ▸ Nat.mod_modEq A M
  refine hh.symm.trans (Nat.ModEq.trans ?_ (ra.add (Nat.mod_modEq (h+M-a) M).symm))
  have la : a<M := a0 ▸ Nat.mod_lt _ (by rw [hm]; positivity)
  rw [Nat.add_sub_of_le (la.le.trans (Nat.le_add_left M h))]
  simpa only [add_zero] using ((Nat.modEq_zero_iff_dvd.mpr (dvd_refl M)).add_left h).symm

end Octahedral.Grid
