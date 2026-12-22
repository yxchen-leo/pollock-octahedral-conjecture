import LtsAssembly
import GridSound
import GridCertificate
import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1
namespace PollockReverse

theorem get_digits {A B C h r p d D : ℕ} (hp : Nat.Prime p) (e : ℕ) (hdD : d≤D)
    (all : ∀ t : ℕ, t < p^(D+1+e) → t%p^d=r%p^d →
      ∃ x y z : ℕ, x < p^(D+1+e) ∧ y < p^(D+1+e) ∧ z < p^(D+1+e) ∧
        (h*(A*x^2+B*y^2+C*z^2))%p^(D+1+e)=t)
    (k u : ℕ) (hk : k ≤ d+1) (hu : u < p^e) (_unit : u%p ≠ 0)
    (hc : p^k*u ≡ r [MOD p^(min d (k+e))]) :
    ∃ x y z : ℕ, h*(A*x^2+B*y^2+C*z^2) ≡ p^k*u [MOD p^(k+e)] := by
  let m := p^(D+1+e)
  have lower : p^d ∣ m := pow_dvd_pow _ (by omega)
  have upper : p^(k+e) ∣ m := pow_dvd_pow _ (by omega)
  have lift (t : ℕ) (ht : t < m) (hr : t%p^d=r%p^d)
      (he : t ≡ p^k*u [MOD p^(k+e)]) :
      ∃ x y z : ℕ, h*(A*x^2+B*y^2+C*z^2) ≡ p^k*u [MOD p^(k+e)] := by
    obtain ⟨x,y,z,_,_,_,hx⟩ := all t ht hr
    have hm : h*(A*x^2+B*y^2+C*z^2) ≡ t [MOD m] :=
      hx.trans (Nat.mod_eq_of_lt ht).symm
    exact ⟨x,y,z,(hm.of_dvd upper).trans he⟩
  rcases le_total d (k+e) with hd|hd
  · rw [min_eq_left hd] at hc
    have ht : p^k*u < p^(k+e) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_left hu (pow_pos hp.pos _)
    exact lift (p^k*u) (ht.trans_le (Nat.le_of_dvd (pow_pos hp.pos _) upper)) hc (Nat.ModEq.refl _)
  · rw [min_eq_right hd] at hc
    exact lift (r%m) (Nat.mod_lt _ (pow_pos hp.pos _)) (Nat.mod_mod_of_dvd _ lower)
      (((Nat.mod_modEq r m).of_dvd upper).trans hc.symm)

end PollockReverse




-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H1
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Normalize the odd parts, keeping the extra factor of three only on the scale.
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/64fde956331904cdc073b6b91d1b5d90c5388cb0/lean/Extension

namespace PollockOdd

/-- The four compatible pairs of signs at the two odd primes. -/
theorem signs (b c : Bool) :
    ∃ u : ℕ, u^2 ≡ 1 [MOD 5811307335] ∧
      u%3=(if b then 1 else 2) ∧ u%5=(if c then 1 else 4) := by
  cases b <;> cases c
  · exact ⟨5811307334,by decide⟩
  · exact ⟨1162261466,by decide⟩
  · exact ⟨4649045869,by decide⟩
  · exact ⟨1,by decide⟩

theorem shift {S X E u s x e : ℕ}
    (hu : u^2 ≡ 1 [MOD 5811307335])
    (hs : s ≡ u*S [MOD 5811307335])
    (hx : x ≡ u*X [MOD 1937102445])
    (he : e ≡ E [MOD 1937102445]) (W v n q f g i M r : ℕ) (hm : M ∣ 5811307335)
    (good : n*(6*x^2+1)+2*n^3*(W*s)^2 ≡
      24*v*e+6*x*n^2*(W*s)+4*(f^3+g^3+i^3)*q^3*(W*s)^2+
      2*(f+g+i)*q+12*q*r [MOD M]) :
    n*(6*X^2+1)+2*n^3*(W*S)^2 ≡
      24*v*E+6*X*n^2*(W*S)+4*(f^3+g^3+i^3)*q^3*(W*S)^2+
      2*(f+g+i)*q+12*q*r [MOD M] := by
  have unit (t : ℕ) : u^2*t ≡ t [MOD 5811307335] := by
    simpa only [one_mul] using hu.mul_right t
  have mult {a b : ℕ} (h : a ≡ b [MOD 1937102445]) :
      6*a ≡ 6*b [MOD M] := (h.mul_left' 6).of_dvd (hm.trans (by decide))
  have hs2 : (W*s)^2 ≡ (W*S)^2 [MOD M] := by
    have h := (hs.mul_left W).pow 2
    rw [show (W*(u*S))^2=u^2*(W*S)^2 by ring] at h
    exact (h.trans (unit _)).of_dvd hm
  have hx2 : 6*x^2 ≡ 6*X^2 [MOD M] := by
    have h := hx.pow 2
    rw [mul_pow] at h
    exact mult (h.trans ((unit _).of_dvd (by decide)))
  have hxs : 6*x*n^2*(W*s) ≡ 6*X*n^2*(W*S) [MOD M] := by
    have h := hx.mul (hs.of_dvd (by decide))
    rw [show u*X*(u*S)=u^2*(X*S) by ring] at h
    have hm' := mult (h.trans ((unit _).of_dvd (by decide)))
    convert hm'.mul_right (n^2*W) using 1 <;> ring
  have he' : 24*v*e ≡ 24*v*E [MOD M] := by
    convert (mult he).mul_left (4*v) using 1 <;> ring
  have low := ((hx2.add_right 1).mul_left n).add (hs2.mul_left (2*n^3))
  have high := ((((he'.add hxs).add
    (hs2.mul_left (4*(f^3+g^3+i^3)*q^3))).add_right (2*(f+g+i)*q)).add_right (12*q*r))
  exact low.symm.trans (good.trans high)

end PollockOdd

theorem PollockFixed.proof1 : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1.H1 := by
  intro S X E h3 h5
  obtain ⟨u,hu,b,c⟩ := PollockOdd.signs (decide (S%3=1)) (decide (S%5≤2))
  refine ⟨u*S%5811307335,u*X%1937102445,E%1937102445,
    Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),?_,?_,?_⟩
  · rw [Nat.mod_mod_of_dvd _ (by decide : 3∣5811307335),Nat.mul_mod,b]
    have opt : S%3=1 ∨ S%3=2 := by omega
    rcases opt with r|r <;> rw [r] <;> decide
  · rw [Nat.mod_mod_of_dvd _ (by decide : 5∣5811307335),Nat.mul_mod,c]
    have opt : S%5=1 ∨ S%5=2 ∨ S%5=3 ∨ S%5=4 := by omega
    rcases opt with r|r|r|r <;> rw [r] <;> decide
  · exact PollockOdd.shift hu (Nat.mod_modEq _ _) (Nat.mod_modEq _ _) (Nat.mod_modEq _ _)



-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H2
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Adapted from my GridTwo, GridCRT and GridPoint files. No positivity of the quotient is assumed.
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/64fde956331904cdc073b6b91d1b5d90c5388cb0/lean/Extension

namespace PollockRecover

theorem drop_terms {X n v w i S E D : ℕ}
    (e : 2 ∣ S) (p : 2 ∣ n) (h1 : 2^i ∣ 2*v) (h2 : 2^i ∣ 4*w) :
    4*2^i ∣ 24*v*E ∧ 4*2^i ∣ 6*X*n^2*(w*S) ∧
    4*2^i ∣ 2*n^3*(w*S)^2 ∧ 4*2^i ∣ 4*D*(w*S)^2 := by
  obtain ⟨s,rfl⟩ := e
  obtain ⟨a,rfl⟩ := p
  obtain ⟨m,hm⟩ := h1
  obtain ⟨k,hk⟩ := h2
  refine ⟨⟨3*m*E,?_⟩,⟨3*X*a^2*k*s,?_⟩,⟨4*a^3*k*w*s^2,?_⟩,⟨D*k*w*s^2,?_⟩⟩
  · rw [show 4*2^i*(3*m*E) = 12*(2^i*m)*E by ring,← hm]
    ring
  · rw [show 4*2^i*(3*X*a^2*k*s) = 12*X*a^2*(2^i*k)*s by ring,← hk]
    ring
  · rw [show 4*2^i*(4*a^3*k*w*s^2) = 16*a^3*(2^i*k)*w*s^2 by ring,← hk]
    ring
  · rw [show 4*2^i*(D*k*w*s^2) = 4*D*(2^i*k)*w*s^2 by ring,← hk]
    ring

theorem binary_transfer :
    ∀ W v n q f g i k D u S X E : ℕ, S%2=0 → D=X^2%256 → 2∣n →
    k≤8 → 2^k∣2*v → 2^k∣4*W →
    n*(6*D+1) ≡ (2*(f+g+i)+12*u)*q [MOD 4*2^k] →
    n*(6*X^2+1)+2*n^3*(W*S)^2 ≡
      24*v*E+6*X*n^2*(W*S)+4*(f^3+g^3+i^3)*q^3*(W*S)^2+2*(f+g+i)*q+12*q*u [MOD 4*2^k] := by
  intro W v n q f g i k D u S X E e hD p hk h1 h2 eq
  have a0 : n*(6*X^2+1) ≡ n*(6*D+1) [MOD 4*2^k] := by
    have h : X^2 ≡ D [MOD 256] := hD ▸ (Nat.mod_modEq _ 256).symm
    obtain ⟨j,hj⟩ := p
    have pow : 2^k ∣ 256 := Nat.pow_dvd_pow 2 hk
    have dv : 4*2^k ∣ (n*6)*256 := by
      rw [hj,show 2*j*6*256=4*256*(j*3) by ring]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ pow) _
    have aux := ((h.mul_left' (n*6)).of_dvd dv).add_right n
    convert aux using 1 <;> ring
  obtain ⟨a,b,c,d⟩ := drop_terms (X:=X) (E:=E)
    (D:=(f^3+g^3+i^3)*q^3) (Nat.dvd_of_mod_eq_zero e) p h1 h2
  rw [← mul_assoc 4] at d
  have aux := ((Nat.modEq_zero_iff_dvd.mpr a).add
    (Nat.modEq_zero_iff_dvd.mpr b)).add (Nat.modEq_zero_iff_dvd.mpr d)
  have low := (a0.trans eq).add (Nat.modEq_zero_iff_dvd.mpr c)
  have hi := (aux.add_right (2*(f+g+i)*q)).add_right (12*q*u)
  refine low.trans (Nat.ModEq.trans ?_ hi.symm)
  convert Nat.ModEq.refl ((2*(f+g+i)+12*u)*q) (n:=4*2^k) using 1 <;> ring

theorem integral_residue {a b d : ℕ} (h : a ≡ b [MOD d]) :
    ∃ r : ℕ, r < 311040 ∧ a ≡ b+d*r [MOD d*311040] := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp (Int.natCast_modEq_iff.mpr h.symm)
  let r := (t % 311040).toNat
  have hr : (r : ℤ) ≡ t [ZMOD 311040] := by
    unfold r
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    exact Int.mod_modEq _ _
  refine ⟨r,by unfold r; omega,?_⟩
  apply Int.natCast_modEq_iff.mp
  push_cast
  rw [ht]
  exact (hr.symm.mul_left' (c := (d : ℤ))).add_left b

private theorem cancel_quotient {a b d m n u r : ℕ}
    (h : a ≡ b+d*r [MOD m*n]) (hu : a ≡ b+d*u [MOD m*n])
    {c : ℕ} (hc : d = m*c) (hm : m ≠ 0) (hn : n.Coprime c) :
    r ≡ u [MOD n] := by
  have e : d*r ≡ d*u [MOD m*n] :=
    Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) (h.symm.trans hu)
  rw [hc,mul_assoc,mul_assoc] at e
  exact Nat.ModEq.cancel_left_of_coprime hn (Nat.ModEq.mul_left_cancel' hm e)

theorem join_residues {a c b i j u v w : ℕ} (hi : i ≤ 8) (hj : j ≤ 5)
    (h2 : a ≡ c+12*3^b*u [MOD 4*2^i])
    (h3 : a ≡ c+12*3^b*v [MOD 3*3^b*3^j])
    (h5 : a ≡ c+12*3^b*w [MOD 5]) :
    ∃ r : ℕ, r < 311040 ∧ a ≡ c+12*3^b*r [MOD 12*3^b*311040] ∧
      r ≡ u [MOD 2^i] ∧ r ≡ v [MOD 3^j] ∧ r ≡ w [MOD 5] := by
  have h0 : a ≡ c [MOD 12*3^b] := by
    rw [show 12*3^b = 4*(3*3^b) by ring,← Nat.modEq_and_modEq_iff_modEq_mul]
    · constructor
      · refine (h2.of_dvd (dvd_mul_right _ _)).trans ?_
        have hd : 4 ∣ 12*3^b*u := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
        simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hd).add_left c
      · refine (h3.of_dvd (dvd_mul_right _ _)).trans ?_
        have hd : 3*3^b ∣ 12*3^b*v :=
          dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right (by decide : 3 ∣ 12) _) _
        simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hd).add_left c
    · have cp : Nat.Coprime 4 3 := by decide
      exact cp.mul_right (cp.pow_right _)
  obtain ⟨r,hr,h⟩ := integral_residue h0
  have cp : Nat.Coprime 2 3 := by decide
  have c5 : Nat.Coprime 5 (12*3^b) :=
    (show Nat.Coprime 5 12 by decide).mul_right ((show Nat.Coprime 5 3 by decide).pow_right _)
  refine ⟨r,hr,h,?_,?_,?_⟩
  · have hd : 4*2^i ∣ 12*3^b*311040 :=
      Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by decide : 4 ∣ 12) _)
        ((Nat.pow_dvd_pow 2 hi).trans (by decide))
    exact cancel_quotient (h.of_dvd hd) h2 (c:=3*3^b) (by ring) (by decide)
      ((cp.mul_right (cp.pow_right _)).pow_left _)
  · have hd : 3*3^b*3^j ∣ 12*3^b*311040 :=
      Nat.mul_dvd_mul (Nat.mul_dvd_mul_right (by decide : 3 ∣ 12) _)
        ((Nat.pow_dvd_pow 3 hj).trans (by decide))
    exact cancel_quotient (h.of_dvd hd) h3 (c:=4) (by ring) (by positivity)
      ((show Nat.Coprime 3 4 by decide).pow_left _)
  · have hd : 5 ∣ 12*3^b*311040 := dvd_mul_of_dvd_right (by decide) _
    apply Nat.ModEq.cancel_left_of_coprime c5
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) ((h.of_dvd hd).symm.trans h5)

end PollockRecover

theorem PollockFixed.proof2 : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1.H2 := by
  intro W v b n k j u r t f g i S X E D hv parity square even hk hj dv dw q L T derivative h3 h5
  have h2 := PollockRecover.binary_transfer W v n q f g i k D u S X E
    parity square even hk dv dw derivative
  obtain ⟨m,hm,eq,d2,d3,d5⟩ :=
    PollockRecover.join_residues (a:=L) (c:=T) (b:=b) hk hj h2 h3 h5
  refine ⟨m,hm,d2,d3,d5,?_⟩
  dsimp only [L,T,q] at eq ⊢
  rw [show 805306368=24*(W*v) by rw [hv]]
  convert eq.mul_left' W using 1 <;> ring



-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H3
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Carry local tests to higher precision by scaling all three coordinates together.
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/64fde956331904cdc073b6b91d1b5d90c5388cb0/lean/Extension

namespace PollockTail

/-- Keep the parity of a valuation above the threshold. -/
theorem lower {k d : ℕ} (hd : d≤k) :
    ∃ l a : ℕ, d≤l ∧ l≤d+1 ∧ k=l+2*a := by
  exact ⟨d+(k-d)%2,(k-d)/2,by omega,by omega,by omega⟩

theorem increase {x y z A B C h p k u e : ℕ}
    (sol : h*(A*x^2+B*y^2+C*z^2) ≡ p^k*u [MOD p^(k+e)]) (a : ℕ) :
    ∃ x y z : ℕ, h*(A*x^2+B*y^2+C*z^2) ≡ p^(k+2*a)*u [MOD p^(k+2*a+e)] := by
  refine ⟨x*p^a,y*p^a,z*p^a,?_⟩
  rw [show k+2*a+e=k+e+2*a by omega, pow_add p (k+e), pow_add p k (2*a),
      mul_comm 2 a, pow_mul]
  convert sol.mul_right' ((p^a)^2) using 1 <;> ring

end PollockTail

theorem PollockFixed.proof3 : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1.H3 := by
  intro p d D R m A B C h hD hm e check k u _ hu hunit link
  have lower : p^k*u ≡ R [MOD p^(min d (k+e))] := by
    have h1 : min d (k+e) ≤ min D (k+e) := by omega
    exact (link.of_dvd (pow_dvd_pow _ h1)).trans
      (hm.of_dvd (pow_dvd_pow _ (min_le_left _ _)))
  by_cases small : k≤d+1
  · exact check k u small hu hunit lower
  obtain ⟨l,a,dl,ll,rfl⟩ := PollockTail.lower (show d≤k by omega)
  have zeros (j : ℕ) (dj : d≤j) : p^j*u ≡ 0 [MOD p^d] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ dj) _)
  rw [min_eq_left (by omega : d≤l+2*a+e)] at lower
  have left : p^l*u ≡ R [MOD p^(min d (l+e))] := by
    rw [min_eq_left (by omega : d≤l+e)]
    exact ((zeros l dl).trans (zeros (l+2*a) (by omega)).symm).trans lower
  obtain ⟨x,y,z,rep⟩ := check l u ll hu hunit left
  exact PollockTail.increase rep a

open Octahedral Octahedral.Grid Octahedral.Transfer

namespace PollockProfile

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem encode {a b c : ℕ} (mem : (a,b,c) ∈ [(1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(1,1,8),(1,1,9),(1,1,12),(1,1,16),(1,1,24),(1,2,2),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,2,8),(1,2,10),(1,2,16),(1,2,32),(1,3,3),(1,3,4),(1,3,6),(1,3,9),(1,3,10),(1,3,12),(1,3,18),(1,3,30),(1,3,36),(1,4,4),(1,4,6),(1,4,8),(1,4,12),(1,4,16),(1,4,24),(1,4,36),(1,5,5),(1,5,8),(1,5,10),(1,5,25),(1,5,40),(1,6,6),(1,6,9),(1,6,16),(1,6,18),(1,6,24),(1,8,8),(1,8,16),(1,8,24),(1,8,32),(1,8,40),(1,8,64),(1,9,9),(1,9,12),(1,9,24),(1,10,30),(1,12,12),(1,16,16),(1,16,24),(1,16,48),(1,24,24),(1,24,72),(1,40,120),(1,48,144),(2,2,3),(2,3,3),(2,3,6),(2,3,8),(2,3,9),(2,3,12),(2,3,18),(2,3,48),(2,5,6),(2,5,10),(2,5,15),(2,6,9),(2,6,15),(3,3,4),(3,3,8),(3,4,4),(3,4,12),(3,4,36),(3,8,8),(3,8,12),(3,8,24),(3,8,48),(3,8,72),(3,10,30),(3,16,48),(3,40,120),(5,6,15),(5,8,24),(5,8,40),(8,9,24),(8,15,24)]) :
    b < 49 ∧ c < 145 ∧ (49*a+b)*145+c ∈ [7251,7252,7253,7254,7255,7256,7258,7259,7262,7266,7274,7397,7398,7399,7400,7401,7403,7405,7411,7427,7543,7544,7546,7549,7550,7552,7558,7570,7576,7689,7691,7693,7697,7701,7709,7721,7835,7838,7840,7855,7870,7981,7984,7991,7993,7999,8273,8281,8289,8297,8305,8329,8419,8422,8434,8585,8857,9441,9449,9473,10609,10657,13025,14209,14503,14648,14651,14653,14654,14657,14663,14693,14941,14945,14950,15089,15095,21754,21758,21899,21907,21931,22483,22487,22499,22523,22547,22795,23683,27235,36410,36709,36725,58169,59039] := by
  let triples : List (ℕ × ℕ × ℕ) := [(1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(1,1,8),(1,1,9),(1,1,12),(1,1,16),(1,1,24),(1,2,2),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,2,8),(1,2,10),(1,2,16),(1,2,32),(1,3,3),(1,3,4),(1,3,6),(1,3,9),(1,3,10),(1,3,12),(1,3,18),(1,3,30),(1,3,36),(1,4,4),(1,4,6),(1,4,8),(1,4,12),(1,4,16),(1,4,24),(1,4,36),(1,5,5),(1,5,8),(1,5,10),(1,5,25),(1,5,40),(1,6,6),(1,6,9),(1,6,16),(1,6,18),(1,6,24),(1,8,8),(1,8,16),(1,8,24),(1,8,32),(1,8,40),(1,8,64),(1,9,9),(1,9,12),(1,9,24),(1,10,30),(1,12,12),(1,16,16),(1,16,24),(1,16,48),(1,24,24),(1,24,72),(1,40,120),(1,48,144),(2,2,3),(2,3,3),(2,3,6),(2,3,8),(2,3,9),(2,3,12),(2,3,18),(2,3,48),(2,5,6),(2,5,10),(2,5,15),(2,6,9),(2,6,15),(3,3,4),(3,3,8),(3,4,4),(3,4,12),(3,4,36),(3,8,8),(3,8,12),(3,8,24),(3,8,48),(3,8,72),(3,10,30),(3,16,48),(3,40,120),(5,6,15),(5,8,24),(5,8,40),(8,9,24),(8,15,24)]
  let code := fun t : ℕ × ℕ × ℕ => (49*t.1+t.2.1)*145+t.2.2
  have eq : triples.map code = [7251,7252,7253,7254,7255,7256,7258,7259,7262,7266,7274,7397,7398,7399,7400,7401,7403,7405,7411,7427,7543,7544,7546,7549,7550,7552,7558,7570,7576,7689,7691,7693,7697,7701,7709,7721,7835,7838,7840,7855,7870,7981,7984,7991,7993,7999,8273,8281,8289,8297,8305,8329,8419,8422,8434,8585,8857,9441,9449,9473,10609,10657,13025,14209,14503,14648,14651,14653,14654,14657,14663,14693,14941,14945,14950,15089,15095,21754,21758,21899,21907,21931,22483,22487,22499,22523,22547,22795,23683,27235,36410,36709,36725,58169,59039] := by decide +revert
  have bounds : ∀ t ∈ triples, t.2.1<49 ∧ t.2.2<145 := by decide +revert
  obtain ⟨b1,c1⟩ := bounds _ mem
  refine ⟨b1,c1,?_⟩
  rw [← eq]
  exact List.mem_map.mpr ⟨(a,b,c),mem,rfl⟩

theorem binary {wd a : ℕ} (h : Admitted wd)
    (hd : 6*a^2+1 ≡ da wd [MOD 2^dp wd]) :
    2^prec wd ∣ 2*vi wd ∧ 2^prec wd ∣ 4*wi wd ∧
    nj wd*(6*(a^2%256)+1) ≡ (2*tot (chosen wd).f+12*binTarget wd)*qi wd
      [MOD 4*2^prec wd] := by
  refine ⟨?_,?_,?_⟩
  · rw [vi,mul_comm,← pow_succ]
    exact Nat.pow_dvd_pow 2 h.min1
  · rw [wi,show 4=2^2 by decide,← pow_add]
    have := h.min2
    have := h.dyadic
    apply Nat.pow_dvd_pow
    omega
  · have hv : 2^dp wd ∣ 6*256 :=
      (Nat.pow_dvd_pow 2 h.dp_le).trans (by decide)
    have d := (((Nat.mod_modEq (a^2) 256).mul_left' 6).of_dvd hv).add_right 1
    exact (((d.trans hd).mul_left' (nj wd)).of_dvd h.stable).trans h.binary

theorem pick_uniform {sh : Shelf} (h : sh.checked) (i : ℕ) :
    ∃ sub, valid (sh.get i) sub := by
  induction sh with
  | leaf w => exact ⟨w.2,h⟩
  | fork k l r ih jh =>
    rw [Shelf.checked,Bool.and_eq_true] at h
    rw [Shelf.get]
    split
    · exact ih h.1
    · exact jh h.2

theorem mask_class {h p k s n j u b : ℕ} {g : Triple}
    (hp : 0 < p) (hj : j ≤ k)
    (hb : b &&& profile (scaled h g) p k s n = b)
    (he : b.testBit (start p j+u%p^j)) :
    Lifts h g (p^(k+s)) (p^j) u := by
  intro t ht eq
  exact mask_lifts hp hj (r:=t) (u:=u) eq hb he t ht rfl

theorem uniform_substitution {wd j m t S : ℕ}
    (hj : j ≤ 5) (hi : prec wd ≤ 8)
    (accept : Accepts (chosen wd) (prec wd) j (binTarget wd) m t)
    (cp : Nat.Coprime (33554432*S) 3) :
    ∃ sub : Substitution, Matches (chosen wd) sub ∧
      Lifts sub.h sub.g 4096 (2^prec wd) (binTarget wd) ∧
      Lifts sub.h sub.g 2187 (3^j) (m*(33554432*S)^2) ∧
      Lifts sub.h sub.g 125 5 t := by
  obtain ⟨sub,ok⟩ := pick_uniform table_checked (wd &&& 2047)
  change valid (chosen wd) sub = true at ok
  simp only [Grid.valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,b2⟩,b3⟩,b5⟩ := ok
  refine ⟨sub,⟨h0,h1,h2,h3,h4⟩,mask_class (by decide) hi b2 accept.1,?_,?_⟩
  · have orig : Lifts sub.h sub.g 2187 (3^j) m :=
      mask_class (by decide) hj b3 accept.2.1
    have hz : 3^j ∣ 2187 := Nat.pow_dvd_pow 3 (show j≤7 by omega)
    rw [scaled_iff (by decide) hz] at orig ⊢
    exact (Profiles.square_unit hz (show Nat.Coprime (33554432*S) 2187 from cp.pow_right 7)).mpr orig
  · apply mask_class (p:=5) (j:=1) (by decide) le_rfl b5
    rw [show 2*(chosen wd).five = (chosen wd).five <<< 1 by rw [Nat.shiftLeft_eq,mul_comm],
      start,start,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    simpa using accept.2.2

end PollockProfile

set_option maxHeartbeats 2800000
set_option maxRecDepth 4096


theorem PollockFixed.grid : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1.H4 := by
  intro y z S X E D hy hy' hz _ _ _ h3' h5' der _
  have h3 : S%3 ≠ 0 := by omega
  have h5 : S%5 ≠ 0 := by omega
  obtain ⟨a,rfl⟩ := der
  obtain ⟨idx,hi,sq⟩ := tile_index hy hy' hz
  obtain ⟨l,all,harea⟩ := Octahedral.Grid.all_tiles idx (Nat.zero_le _) hi
  obtain ⟨e,x,s,st⟩ := choose_fifth h5 X E
  have cov : ∃ t ∈ l.flatMap jobs, CoversJob t y z a (state5 e x s) := by
    rcases exhaust_sound (l:=l.flatMap jobs) (seen:=0) (X:=a)
      (by omega : y < 2^27) (by omega : z < 2^28) (state5_lt st)
      (by decide : 20≤20) sq harea with no|c
    · simp at no
    · exact c
  obtain ⟨key,mem,inside,deriv,need⟩ := cov
  obtain ⟨q,hq,mem'⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,yes⟩ := in_checked all hq
  obtain ⟨slot,pos⟩ := List.mem_iff_getElem?.mp mem'
  have lt := (state5_lt st).trans (by decide : 50<96)
  have fit : Fits requested := fun j => (requested_lt j).trans (by decide)
  have bit : (roll (jobs q) requested).testBit (96*slot+state5 e x s) :=
    (roll_bit fit pos lt).trans need
  unfold assess at yes
  obtain ⟨wd,cap,K,root,Y,p,m,arm,ok,hit⟩ :=
    verdict_sound (X:=X) (E:=E) h3 (included_bit yes bit)
  obtain ⟨adm,reg,binary,five⟩ := allowed_sound inside deriv pos lt hit
  obtain ⟨d1,d2,pass2⟩ := PollockProfile.binary adm binary
  obtain ⟨t,ht,pass5⟩ := pass_five adm st five
  obtain ⟨j,hj,mark,pass3⟩ := arm_pass arm adm ok
  have cp : Nat.Coprime (33554432*S) 3 := by
    apply (by decide : Nat.Coprime 33554432 3).mul_left
    rcases Nat.coprime_or_dvd_of_prime Nat.prime_three S with hp|hp
    · exact hp.symm
    exact (h3 (Nat.mod_eq_zero_of_dvd hp)).elim
  rw [shift,mul_comm (nj wd)] at reg
  obtain ⟨ap,lf,lg,li,wf,wg,wi',c,lo,eq,low,high⟩ := reg
  let f := (chosen wd).f
  refine ⟨wi wd,vi wd,bex wd,nj wd,c,f.1,f.2.1,f.2.2,fmin f,prec wd,j,binTarget wd,
    m*(33554432*S)^2,t,scale_eq adm.dyadic,adm.triadic,adm.parity,adm.prec_le,hj,d1,d2,
    lo,eq,ap,lf,lg,li,wf,wg,wi',low,high,pass2,pass3,pass5,?_⟩
  have accept : Accepts (chosen wd) (prec wd) j (binTarget wd) m t :=
    ⟨adm.mark,mark,ht⟩
  obtain ⟨sub,⟨inList,hdiv,ha,hb,hc⟩,two,three,five'⟩ :=
    PollockProfile.uniform_substitution hj adm.prec_le accept cp
  obtain ⟨bl,cl,inCodes⟩ :=
    PollockProfile.encode (a:=sub.g.1) (b:=sub.g.2.1) (c:=sub.g.2.2) inList
  refine ⟨sub.g.1,sub.g.2.1,sub.g.2.2,sub.h,sub.roots.1,sub.roots.2.1,sub.roots.2.2,
    bl,cl,inCodes,hdiv,ha,hb,hc,?_⟩
  intro prime d R pd
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pd
  rcases pd with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact PollockReverse.get_digits (D:=8) Nat.prime_two 3 adm.prec_le two
  · exact PollockReverse.get_digits (D:=5) (by decide : Nat.Prime 3) 1 hj three
  · exact PollockReverse.get_digits (D:=1) (by decide : Nat.Prime 5) 1 (le_refl 1) five'

theorem PollockFixed.residual : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1.H4 := by
  exact OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1.main PollockFixed.proof1 PollockFixed.proof2 PollockFixed.proof3 PollockFixed.grid

theorem PollockFixed.cover : OMA.R_oeis_a282349_R1_H2_R1_H2_R2.H3 := by
  exact LtsAssembly.reduce_cover PollockFixed.residual

theorem PollockFixed.first : type_of% @OMA.S_oeis_a282349.main := by
  exact LtsAssembly.from_residual PollockFixed.residual

theorem PollockFixed.second : type_of% @OMA.S_oeis_a131280.main := by
  exact LtsAssembly.second_from_residual PollockFixed.residual
