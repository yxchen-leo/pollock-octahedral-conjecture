import DirectFilter

/-!
The base trit and base dyadic test cannot rule out any allowed
candidate. The congruences below clear all factors of 3 and 4.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Direct

open Grid Transfer

theorem cube_mod (x : ℤ) : x^3 ≡ x [ZMOD 3] := by
  have t := Cover.initial 0 0 0 x
  norm_num [Cover.phi] at t
  rw [Int.modEq_iff_dvd]
  omega

theorem sums_mod (a b c : ℤ) : a^3+b^3+c^3 ≡ a+b+c [ZMOD 3] :=
  ((cube_mod a).add (cube_mod b)).add (cube_mod c)

theorem constant_mod {D U : ℤ} (d : ℕ) (q j : ℤ) (h : D ≡ U [ZMOD 3]) :
    3 ∣ (j-2*U*q)*((2:ℤ)^d)^2+2*(j^3-2*D*q^3) := by
  have cp : ((2:ℤ)^d)^2 ≡ 1 [ZMOD 3] := by
    rw [← pow_mul,mul_comm,pow_mul]
    simpa only [one_pow] using (by decide : (2:ℤ)^2 ≡ 1 [ZMOD 3]).pow d
  have a := cp.mul_left (j-2*U*q)
  have b := ((cube_mod j).sub ((h.mul_left 2).mul (cube_mod q))).mul_left 2
  apply (a.add b).dvd_iff.mpr
  refine ⟨j-2*U*q,?_⟩
  ring

theorem base_trit {D U : ℤ} (d : ℕ) (q j L G H : ℤ) (h : D ≡ U [ZMOD 3]) :
    3 ∣ num U D q j (2^d) L G H := by
  obtain ⟨r,hr⟩ := constant_mod d q j h
  refine ⟨r+L*(2^d)^3+(G*(j-2*U*q)+2*H^2*j)*(2^d)^2-2*H*j^2*2^d,?_⟩
  unfold num
  linear_combination hr

theorem base_odd (f : Triple) (d q j L G H : ℕ) :
    Test f q j (2^d) L G H 3 0 := by
  rw [test_iff]
  push_cast
  rw [mul_zero,Int.modEq_zero_iff_dvd]
  apply base_trit
  unfold cubes tot
  push_cast
  exact sums_mod ..

theorem base_even {j U : ℕ} (x b : ℕ) (h : j ≡ 2*U [MOD 4]) :
    2 ∣ j ∧ j*(6*x^2+1) ≡ (2*U)*3^b [MOD 4] := by
  have q : 3^b ≡ 1 [MOD 2] := by
    simpa only [one_pow] using (by decide : 3 ≡ 1 [MOD 2]).pow b
  have odd : 6*x^2+1 ≡ 1 [MOD 2] := by
    have : 2 ∣ 6*x^2 := dvd_mul_of_dvd_left (by decide) _
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr this).add_right 1
  have bin := (odd.trans q.symm).mul_left U
  have m : 2*U*(6*x^2+1) ≡ 2*U*3^b [MOD 4] := by
    rw [mul_assoc,mul_assoc 2 U]
    exact bin.mul_left' 2
  exact ⟨(h.dvd_iff (by decide : 2∣4)).mpr (dvd_mul_right 2 U),
    (h.mul_right _).trans m⟩

end Octahedral.Direct
