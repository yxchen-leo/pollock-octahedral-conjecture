import LtsAssembly
import GridSound
import GridCertificate
import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1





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



-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H1
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Adapted from my CubicFilter and GridRoots proofs at the pinned revision.
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/01ded071c0dcc02a7be22ce56c660b59c63e7eb1/lean/Extension

namespace PollockCubic

namespace Cover

def phi (L G H x : ℤ) := 3*L + (1+3*G+6*H^2)*x - 6*H*x^2 + 2*x^3

set_option maxHeartbeats 1600000 in
theorem initial (L G H x : ℤ) : 3 ∣ phi L G H x := by
  have h : 3 ∣ x+2*x^3 := by
    obtain ⟨u,hu⟩ := Int.modEq_iff_add_fac.mp (Int.mod_modEq x 3)
    have key (r t : ℤ) (hr : 0 ≤ r) (hr' : r < 3) : 3 ∣ (r+3*t)+2*(r+3*t)^3 := by
      rw [show (r+3*t)+2*(r+3*t)^3 =
        r+2*r^3+3*(t+6*r^2*t+18*r*t^2+18*t^3) by ring]
      exact dvd_add (by interval_cases r <;> decide) (dvd_mul_right _ _)
    exact hu.symm ▸ key (x%3) u (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
  rw [show phi L G H x = (x+2*x^3) + 3*(L+(G+2*H^2)*x-2*H*x^2) by unfold phi; ring]
  exact dvd_add h (dvd_mul_right _ _)

/- The first-order expansion has unit coefficient even at the first
lifting step. The quadratic and cubic errors vanish at the next level. -/
set_option maxHeartbeats 1600000 in
theorem change {x y : ℤ} (L G H : ℤ) (k : ℕ)
    (same : x ≡ y [ZMOD 3^(k+1)]) :
    phi L G H x + (y-x) ≡ phi L G H y [ZMOD 3^(k+2)] := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_add_fac.mp same
  obtain ⟨t,ht⟩ : (3 : ℤ) ∣ y-x :=
    dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero k)) (Int.modEq_iff_dvd.mp same)
  apply Int.modEq_iff_dvd.mpr
  refine ⟨u*(G+2*H^2-4*H*x-2*H*(y-x)+2*x^2+2*x*(y-x)+2*t*(y-x)),?_⟩
  rw [show 3^(k+2) = (3:ℤ)^(k+1)*3 by ring]
  have du : 3^(k+1)*u = y-x := by rw [hu]; ring
  rw [show (3:ℤ)^(k+1)*3*(u*(G+2*H^2-4*H*x-2*H*(y-x)+2*x^2+2*x*(y-x)+2*t*(y-x))) =
      (3^(k+1)*u)*(3*(G+2*H^2-4*H*x-2*H*(y-x)+2*x^2+2*x*(y-x))+2*(3*t)*(y-x)) by ring,
      du,← ht]
  unfold phi
  ring

set_option maxHeartbeats 1600000 in
theorem unique_digit {L G H x : ℤ} (k : ℕ) (root : 3^(k+1) ∣ phi L G H x) :
    let y := x-phi L G H x
    x ≡ y [ZMOD 3^(k+1)] ∧ 3^(k+2) ∣ phi L G H y ∧
      ∀ z : ℤ, x ≡ z [ZMOD 3^(k+1)] → 3^(k+2) ∣ phi L G H z →
        z ≡ y [ZMOD 3^(k+2)] := by
  intro y
  have hxy : x ≡ y [ZMOD 3^(k+1)] := by
    rw [Int.modEq_iff_dvd, show y-x = -phi L G H x by unfold y; ring]
    exact dvd_neg.mpr root
  have hy := change L G H k hxy
  rw [show phi L G H x+(y-x)=0 by unfold y; ring] at hy
  refine ⟨hxy,Int.modEq_zero_iff_dvd.mp hy.symm,?_⟩
  intro z hz he
  have hz' := (change L G H k hz).trans (Int.modEq_zero_iff_dvd.mpr he)
  rw [show phi L G H x+(z-x)=z-y by unfold y; ring] at hz'
  have key := hz'.add_right y
  simpa only [sub_add_cancel,zero_add] using key

end Cover

def modulus3 : ℕ := 3^19

set_option maxHeartbeats 1600000 in
theorem low_modulus : 3 ∣ modulus3 := by decide

def IsRoot (P H E r : ℕ) : Prop :=
  (P+6*H^2)*r+2*r^3 ≡ 6*H*r^2+24*P*E [MOD modulus3]

set_option maxHeartbeats 1600000 in
private theorem lift_root (L G H c : ℤ) (k : ℕ) :
    ∃ r : ℤ, r ≡ c [ZMOD 3] ∧ 3^(k+1) ∣ Cover.phi L G H r := by
  induction k with
  | zero => exact ⟨c,Int.ModEq.refl _,Cover.initial ..⟩
  | succ k ih =>
    obtain ⟨r,hr,hd⟩ := ih
    obtain ⟨a,b,_⟩ := Cover.unique_digit k hd
    exact ⟨_,(a.symm.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero k))).trans hr,b⟩

set_option maxHeartbeats 1600000 in
theorem root_at {P : ℕ} (hP : P ≡ 1 [MOD 3]) (H E c : ℕ) :
    ∃ r : ℕ, r ≡ c [MOD 3] ∧ IsRoot P H E r := by
  obtain ⟨g,hg⟩ := Int.modEq_iff_add_fac.mp (Int.natCast_modEq_iff.mpr hP.symm)
  push_cast at hg
  obtain ⟨x,hx,h⟩ := lift_root (-8*P*E) g H c 18
  let r := (x % modulus3).toNat
  have hr : (r : ℤ) ≡ x [ZMOD (modulus3 : ℤ)] := by
    unfold r
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (modulus3 : ℤ) ≠ 0))]
    exact Int.mod_modEq ..
  refine ⟨r,Int.natCast_modEq_iff.mp ((hr.of_dvd (by decide : (↑3 : ℤ) ∣ modulus3)).trans hx),?_⟩
  have he : (↑P+6*(H:ℤ)^2)*x+2*x^3 ≡
      6*(H:ℤ)*x^2+24*P*E [ZMOD (modulus3 : ℤ)] := by
    rw [Int.modEq_iff_dvd,show 6*(H:ℤ)*x^2+24*P*E-((↑P+6*(H:ℤ)^2)*x+2*x^3)
          = -Cover.phi (-8*P*E) g H x by unfold Cover.phi; rw [hg]; ring]
    rw [modulus3]
    push_cast
    exact dvd_neg.mpr h
  apply Int.natCast_modEq_iff.mp
  push_cast
  exact (((hr.mul_left _).add ((hr.pow 3).mul_left _)).trans he).trans
    (((hr.symm.pow 2).mul_left _).add_right _)

set_option maxHeartbeats 1600000 in
theorem distinct_units {a b : ℕ} (h : a%3 ≠ b%3) :
    IsUnit ((a : ZMod modulus3) - b) := by
  let _ : NeZero modulus3 := ⟨by decide⟩
  let x : ZMod modulus3 := a-b
  have e : a ≡ x.val+b [MOD modulus3] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_add,ZMod.natCast_zmod_val]
    exact (sub_add_cancel ..).symm
  have cp : Nat.Coprime 3 x.val := by
    rcases Nat.coprime_or_dvd_of_prime Nat.prime_three x.val with g|g
    · exact g
    exfalso
    apply h
    have t := (Nat.modEq_zero_iff_dvd.mpr g).add_right b
    rw [zero_add] at t
    exact (e.of_dvd low_modulus).trans t
  have key := (ZMod.isUnit_iff_coprime x.val modulus3).mpr (cp.symm.pow_right 19)
  rwa [ZMod.natCast_zmod_val] at key

set_option maxHeartbeats 1600000 in
private theorem secant {P H E a b : ℕ} (ha : IsRoot P H E a) (hb : IsRoot P H E b)
    (ab : a%3 ≠ b%3) :
    (P : ZMod modulus3)+6*H^2+2*(a^2+(a:ZMod modulus3)*b+b^2) = 6*H*(a+b) := by
  have ea := (ZMod.natCast_eq_natCast_iff ..).mpr ha
  have eb := (ZMod.natCast_eq_natCast_iff ..).mpr hb
  push_cast at ea eb
  apply (distinct_units ab).mul_left_cancel
  linear_combination ea - eb

set_option maxHeartbeats 1600000 in
theorem vieta {P H E a b c : ℕ} (ha : IsRoot P H E a)
    (hb : IsRoot P H E b) (hc : IsRoot P H E c)
    (ab : a%3 ≠ b%3) (ac : a%3 ≠ c%3) (bc : b%3 ≠ c%3) :
    a+b+c ≡ 3*H [MOD modulus3] ∧
    2*(a*b+a*c+b*c) ≡ P+6*H^2 [MOD modulus3] := by
  have x := secant ha hb ab
  have y := secant ha hc ac
  have e : (a : ZMod modulus3)+b+c = 3*H := by
    have h2 : IsUnit (2 : ZMod modulus3) :=
      (ZMod.isUnit_iff_coprime 2 modulus3).mpr (by decide)
    apply h2.mul_left_cancel
    apply (distinct_units bc).mul_left_cancel
    linear_combination x-y
  constructor
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    exact e
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    linear_combination 2*((a:ZMod modulus3)+b)*e - x

structure Roots (S X E P H a b c : ℕ) : Prop where
  inv : P*(33554432*S)^2 ≡ 1 [MOD modulus3]
  fixed : H*(33554432*S) ≡ X [MOD modulus3]
  ra : IsRoot P H E a
  rb : IsRoot P H E b
  rc : IsRoot P H E c
  a0 : a%3=0
  b1 : b%3=1
  c2 : c%3=2
  sum : a+b+c ≡ 3*H [MOD modulus3]
  quad : 2*(a*b+a*c+b*c) ≡ P+6*H^2 [MOD modulus3]

set_option maxHeartbeats 1600000 in
theorem choose_roots {S : ℕ} (hs : S%3 ≠ 0) (X E : ℕ) :
    ∃ P H a b c : ℕ, Roots S X E P H a b c := by
  let _ : NeZero modulus3 := ⟨by decide⟩
  let W := 33554432*S
  let I := ((W : ZMod modulus3)⁻¹).val
  have hd : Nat.Coprime W modulus3 := by
    have p : Nat.Coprime 3 S := by
      rcases Nat.coprime_or_dvd_of_prime Nat.prime_three S with h|h
      · exact h
      · exact (hs (Nat.mod_eq_zero_of_dvd h)).elim
    exact ((show Nat.Coprime 33554432 3 by decide).mul_left p.symm).pow_right 19
  have e : I*W ≡ 1 [MOD modulus3] := by
    rw [mul_comm]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,Nat.cast_one]
    exact ZMod.mul_val_inv hd
  have hP : I^2 ≡ 1 [MOD 3] := by
    have hn : I%3 ≠ 0 := by
      intro u
      have r := (show I ≡ 0 [MOD 3] from u).mul_right W
      rw [zero_mul] at r
      exact (by decide : ¬ 0 ≡ 1 [MOD 3]) (r.symm.trans (e.of_dvd low_modulus))
    refine ((Nat.mod_modEq I 3).symm.pow 2).trans ?_
    rcases (show I%3=1 ∨ I%3=2 by omega) with g|g <;> rw [g] <;> decide
  obtain ⟨a,ha,ra⟩ := root_at hP (X*I) E 0
  obtain ⟨b,hb,rb⟩ := root_at hP (X*I) E 1
  obtain ⟨c,hc,rc⟩ := root_at hP (X*I) E 2
  change a%3=0 at ha
  change b%3=1 at hb
  change c%3=2 at hc
  obtain ⟨sm,qu⟩ := vieta ra rb rc (by rw [ha,hb]; decide) (by rw [ha,hc]; decide)
    (by rw [hb,hc]; decide)
  refine ⟨I^2,X*I,a,b,c,?_,?_,ra,rb,rc,ha,hb,hc,sm,qu⟩
  · simpa only [W,mul_pow,one_pow] using e.pow 2
  · rw [mul_assoc]
    simpa only [mul_one] using e.mul_left X

end PollockCubic

theorem PollockRoot.one : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1.H1 := by
  intro S X E hs
  obtain ⟨P,H,a,b,c,w⟩ := PollockCubic.choose_roots (S:=S) (by omega) X E
  refine ⟨P,H,a,b,c,w.inv,w.fixed,w.a0,w.b1,w.c2,w.sum,w.quad,?_⟩
  intro r mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact w.ra
  · exact w.rb
  · exact w.rc



-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H2
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Adapted from GridIdentity and GridNormalize. The quotient can be negative.
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/01ded071c0dcc02a7be22ce56c660b59c63e7eb1/lean/Extension

namespace PollockUndo

def modulus3 : ℕ := 3^19

set_option maxHeartbeats 3600000 in
theorem arm_identity {F : Type} [CommRing F]
    (v q n r X E T U D P H Y p t m : F)
    (unit : IsUnit v)
    (inv : P*(v*T)^2=1) (fixed : H*(v*T)=X)
    (root : (P+6*H^2)*r+2*r^3=6*H*r^2+24*P*E)
    (split : n=v*r+q*t)
    (cp : q*(t-2*U)*(P-p)=0)
    (cy : 3*q*(H-r-Y)=0)
    (test : q*(v*v*(t*p+6*t*Y*Y)+2*q*q*t*t*t) =
      q*(v*v*(2*U*p+12*m)+6*v*q*t*t*Y+4*q*q*D)) :
    n*(6*X^2+1)+2*n^3*T^2 =
      24*v*E+6*X*n^2*T+4*D*q^3*T^2+2*U*q+12*q*(m*(v*T)^2) := by
  let B := n*(P+6*H^2)*v^2 + 2*n^3 - 24*P*E*v^3 - 6*H*n^2*v -
    4*D*q^3 - 2*U*q*v^2*P
  have ev : B = 12*q*v^2*m := by
    unfold B
    rw [split]
    linear_combination v^3*root + v^2*cp + (2*v^2*t*(H-r+Y)-2*v*q*t^2)*cy + test
  have norm : v^2 * (n*(6*X^2+1)+2*n^3*T^2 -
      (24*v*E+6*X*n^2*T+4*D*q^3*T^2+2*U*q)) = (v*T)^2 * B := by
    unfold B
    rw [← fixed]
    linear_combination (24*v^3*E+2*U*q*v^2-n*v^2)*inv
  apply (unit.pow 2).mul_left_cancel
  rw [ev] at norm
  linear_combination norm

set_option maxHeartbeats 3600000 in
private theorem vanish_p {q g K t u P p : ℕ} (hK : K=q*g)
    (ht : t ≡ 2*u [MOD 3]) (hp : P ≡ p [MOD g]) :
    (q : ZMod (3*K)) * (t-2*(u : ZMod (3*K))) * (P-(p : ZMod (3*K))) = 0 := by
  have a := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr ht.symm)
  have b := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hp.symm)
  have e : ((↑(3*K : ℕ)) : ℤ) ∣
      (q : ℤ) * ((t : ℤ)-↑(2*u : ℕ)) * ((P : ℤ)-p) := by
    rw [hK,Nat.cast_mul,Nat.cast_mul]
    rw [mul_left_comm (↑(3:ℕ) : ℤ) (q:ℤ),mul_assoc (q:ℤ) ((t : ℤ)-↑(2*u : ℕ))]
    exact mul_dvd_mul (dvd_refl (q:ℤ)) (mul_dvd_mul a b)
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr e
  push_cast at h
  exact h

set_option maxHeartbeats 3600000 in
private theorem vanish_y {q g K H r Y : ℕ} (hK : K=q*g)
    (hh : H ≡ r+Y [MOD g]) :
    3*(q : ZMod (3*K)) * (H-(r : ZMod (3*K))-Y) = 0 := by
  have e : 3*q*H ≡ 3*q*(r+Y) [MOD 3*K] := by
    rw [hK,← mul_assoc]
    exact hh.mul_left' _
  have h := (ZMod.natCast_eq_natCast_iff ..).mpr e
  push_cast at h
  linear_combination h

set_option maxHeartbeats 3600000 in
theorem undo_three {U D : ℕ} {q g K t n v T X E P H r Y p m : ℕ}
    (hK : K=q*g) (hm : 3*K ∣ modulus3) (hv : Nat.Coprime v modulus3)
    (inv : P*(v*T)^2 ≡ 1 [MOD modulus3]) (fixed : H*(v*T) ≡ X [MOD modulus3])
    (hr : (P+6*H^2)*r+2*r^3 ≡ 6*H*r^2+24*P*E [MOD modulus3]) (hn : n ≡ v*r+q*t [MOD 3*K])
    (ht : t ≡ 2*U [MOD 3]) (hp : P ≡ p [MOD g]) (hh : H ≡ r+Y [MOD g])
    (test : v*v*(t*p+6*t*Y*Y)+2*q*q*t*t*t ≡
      v*v*(2*U*p+12*m)+6*v*q*t*t*Y+4*q*q*D [MOD 3*g]) :
    n*(6*X^2+1)+2*n^3*T^2 ≡ 24*v*E+6*X*n^2*T+4*D*q^3*T^2+
      2*U*q+12*q*(m*(v*T)^2) [MOD 3*q*g] := by
  have t' := test.mul_left' q
  rw [show q*(3*g)=3*K by rw [hK]; ring] at t'
  have te := (ZMod.natCast_eq_natCast_iff ..).mpr t'
  have i := (ZMod.natCast_eq_natCast_iff ..).mpr (inv.of_dvd hm)
  have hx := (ZMod.natCast_eq_natCast_iff ..).mpr (fixed.of_dvd hm)
  have rt := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.of_dvd hm hr)
  have zn := (ZMod.natCast_eq_natCast_iff ..).mpr hn
  push_cast at te i hx rt zn
  have hunit : IsUnit (v : ZMod (3*K)) :=
    (ZMod.isUnit_iff_coprime ..).mpr (hv.of_dvd_right hm)
  rw [mul_assoc 3 q g,← hK]
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  exact arm_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hunit i hx rt zn
    (vanish_p hK ht hp) (vanish_y hK hh) te

end PollockUndo

theorem PollockRoot.two : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1.H2 := by
  intro W v b n j S X E P H R U D p Y T m hv b13 j5 inv fixed root q hn ht hp hy test
  have dm : 3*(q*3^j) ∣ 3^19 := by
    unfold q
    rw [← pow_add,← pow_succ']
    exact Nat.pow_dvd_pow 3 (by omega)
  have dv : v ∣ 33554432 := ⟨W,by rw [mul_comm]; exact hv.symm⟩
  have cp : v.Coprime PollockUndo.modulus3 :=
    (by decide : Nat.Coprime 33554432 (3^19)).of_dvd_left dv
  have es : v*(W*S) = 33554432*S := by
    rw [← mul_assoc,mul_comm v,hv]
  rw [← es] at inv fixed ⊢
  rw [mul_assoc 3 q] at hn
  exact PollockUndo.undo_three (K:=q*3^j) rfl dm cp inv fixed root hn ht hp hy test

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

theorem uniform_substitution {wd j m t : ℕ}
    (hj : j ≤ 5) (hi : prec wd ≤ 8)
    (accept : Accepts (chosen wd) (prec wd) j (binTarget wd) m t) :
    ∃ sub : Substitution, Matches (chosen wd) sub ∧
      Lifts sub.h sub.g 4096 (2^prec wd) (binTarget wd) ∧
      Lifts sub.h sub.g 2187 (3^j) m ∧
      Lifts sub.h sub.g 125 5 t := by
  obtain ⟨sub,ok⟩ := pick_uniform table_checked (wd &&& 2047)
  change valid (chosen wd) sub = true at ok
  simp only [Grid.valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,b2⟩,b3⟩,b5⟩ := ok
  refine ⟨sub,⟨h0,h1,h2,h3,h4⟩,mask_class (by decide) hi b2 accept.1,?_,?_⟩
  · exact mask_class (by decide) hj b3 accept.2.1
  · apply mask_class (p:=5) (j:=1) (by decide) le_rfl b5
    rw [show 2*(chosen wd).five = (chosen wd).five <<< 1 by rw [Nat.shiftLeft_eq,mul_comm],
      start,start,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    simpa using accept.2.2

end PollockProfile

set_option maxHeartbeats 2800000
set_option maxRecDepth 4096


open Octahedral Octahedral.Grid Octahedral.Transfer

namespace PollockBranches
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

structure FrameInput (P H A B C : ℕ) : Prop where
  a0 : A%3=0
  b1 : B%3=1
  c2 : C%3=2
  sum : A+B+C ≡ 3*H [MOD 729]
  quad : 2*(A*B+A*C+B*C) ≡ P+6*H^2 [MOD 729]

structure Path (keys : List ℕ) (X0 P0 cap K r Y p : ℕ) : Prop where
  depth : ∃ k : ℕ, K=3^k
  limit : ∃ j : ℕ, cap=3^j ∧ j≤5
  anchor : ∃ ρ ∈ keys, ρ%(3*K)=r ∧ P0 ≡ p [MOD cap] ∧ X0 ≡ ρ+Y [MOD cap]

theorem extend_path {keys : List ℕ} {X0 P0 cap K r Y p : ℕ} (h : Path keys X0 P0 cap K r Y p) :
    ∃ i : ℕ, i < 3 ∧ Path keys X0 P0 cap (K*3) (r+K*3*i) Y p := by
  obtain ⟨k,hk⟩ := h.depth
  obtain ⟨ρ,hr,er,hp,hy⟩ := h.anchor
  have hm : 0 < 3*K := by rw [hk]; positivity
  obtain ⟨i,lt,e⟩ := digit ρ hm
  refine ⟨i,lt,⟨k+1,by rw [hk,pow_succ]⟩,h.limit,ρ,hr,?_,hp,hy⟩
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

theorem read_path {keys : List ℕ} {X0 P0 cap K r Y p wd m : ℕ}
    (h : Path keys X0 P0 cap K r Y p) (a : Admitted wd) (ok : test3 wd cap K r Y p m) :
    ∃ R ∈ keys, ∃ j T : ℕ,
      j≤5 ∧ (chosen wd).three.testBit (start 3 j + m%3^j) ∧
      nj wd ≡ vi wd*R + qi wd*T [MOD 3*qi wd*3^j] ∧
      T ≡ 2*tot (chosen wd).f [MOD 3] ∧
      P0 ≡ p [MOD 3^j] ∧ X0 ≡ R+Y [MOD 3^j] ∧
      vi wd*vi wd*(T*p+6*T*Y*Y)+2*qi wd*qi wd*T*T*T ≡
        vi wd*vi wd*(2*tot (chosen wd).f*p+12*m)+6*vi wd*qi wd*T*T*Y+
        4*qi wd*qi wd*cubes (chosen wd).f [MOD 3*3^j] := by
  obtain ⟨k,hk⟩ := h.depth
  obtain ⟨l,hc,lh⟩ := h.limit
  obtain ⟨ρ,hr,er,hp,hy⟩ := h.anchor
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
  let v := vi wd
  let q := qi wd
  let z := nj wd + v*(3*K-r)
  let t := z/q
  have hz : z ≡ 2*uSum wd*q [MOD 3*q] := eq_test h3
  rw [a.u] at hz
  obtain ⟨hn,ht⟩ := quotient_digit_spec (by unfold q qi; positivity : 0 < q)
    (show 0<K by rw [hk]; positivity) er hz
  change nj wd ≡ v*ρ+q*t [MOD 3*K] at hn
  rw [eq,← mul_assoc] at hn
  refine ⟨ρ,hr,j,t,h5,triadic_mark a.toFields h5 hmark,hn,ht,hp.of_dvd g,hy.of_dvd g,?_⟩
  rcases last with z0|hh
  · have e0 : K / qi wd = 1 := eq_test z0
    rw [← ed,e0,mul_one]
    exact test_precision_zero ht v q p Y m
  · have b : v*v*(t*p+6*t*Y*Y)+2*q*q*t*t*t ≡
        v*v*(2*uSum wd*p+12*m)+6*v*q*t*t*Y+4*q*q*dSum wd [MOD 3*(K/qi wd)] :=
      eq_test hh
    rw [ed,a.u,a.d] at b
    exact b

def Result (s : Bundle) (keys : List ℕ) (X0 P0 bit : ℕ) : Prop :=
  ∃ wd cap K r Y p m : ℕ, Path keys X0 P0 cap K r Y p ∧
    test3 wd cap K r Y p m ∧ (allowed s wd).testBit bit = true

theorem pick_single {s : Bundle} {keys : List ℕ} {X0 P0 bit cap K r Y p m i : ℕ}
    (arm : Path keys X0 P0 cap K r Y p) (hit : (single s cap K r Y p m i).testBit bit) :
    Result s keys X0 P0 bit := by
  cases i with
  | zero => simp [single] at hit
  | succ i =>
    rw [single] at hit
    obtain ⟨h,b⟩ := hit_guard hit
    exact ⟨_,_,_,_,_,_,_,arm,h,b⟩

theorem pick_path {s : Bundle} {keys : List ℕ} {X0 P0 bit cap K r Y p fuel i : ℕ}
    (arm : Path keys X0 P0 cap K r Y p) (hit : (runArm s cap Y p fuel K r i).testBit bit) :
    Result s keys X0 P0 bit := by
  induction fuel generalizing K r i with
  | zero =>
    change (0 : ℕ).testBit bit = true at hit
    simp at hit
  | succ fuel ih =>
    let w := fetch s.tape 100 (i-16777216)
    let a := pick w 25 33554431
    let b := pick w 50 33554431
    let c := w >>> 75
    let go := runArm s cap Y p fuel
    change (bif Nat.ble i 16777215 then single s cap K r Y p (i >>> 16) (i &&& 65535)
      else go K r (w &&& 33554431) |||
        (bif Nat.beq a 0 then go K r b ||| go K r c else
          go (K*3) r a &&& go (K*3) (r+K*3) b &&& go (K*3) (r+2*(K*3)) c)).testBit bit = true at hit
    rcases hit_cond hit with ⟨_,h⟩|⟨_,h⟩
    · exact pick_single arm h
    rcases hit_or h with h|h
    · exact ih arm h
    rcases hit_cond h with ⟨_,h⟩|⟨_,h⟩
    · rcases hit_or h with h|h <;> exact ih arm h
    obtain ⟨i,hi,lift⟩ := extend_path arm
    obtain ⟨h01,h2⟩ := hit_and h
    obtain ⟨h0,h1⟩ := hit_and h01
    interval_cases i
    · rw [mul_zero,add_zero] at lift
      exact ih lift h0
    · rw [mul_one] at lift
      exact ih lift h1
    · rw [mul_comm (K*3) 2] at lift
      exact ih lift h2

private theorem third_choose {f : ℕ → ℕ} {bit k : ℕ} (hk : k < 3)
    (h : (bif Nat.beq k 0 then f 0 else bif Nat.beq k 1 then f 1 else f 2).testBit bit) :
    (f k).testBit bit = true := by
  interval_cases k <;> exact h

theorem pick_group {s : Bundle} {next : Cont} {keys : List ℕ} {X0 P0 bit a b c M H P x code i j k : ℕ}
    (hit : (group s next a b c M H P x code).testBit bit)
    (hi : i < 3) (hj : j < 3) (hk : k < 3) (hz : (6+x-i-j)%3=k)
    (ha : Path keys X0 P0 M M (a+M*i) ((H+M-a)%M) P)
    (hb : Path keys X0 P0 M M (b+M*j) ((H+M-b)%M) P)
    (hc : Path keys X0 P0 M M (c+M*k) ((H+M-c)%M) P)
    (ih : ∀ idx, (next (a+M*i) (b+M*j) (c+M*k) idx).testBit bit → Result s keys X0 P0 bit) :
    Result s keys X0 P0 bit := by
  rw [group_eq] at hit
  have e := meet9_bit hit hi hj
  unfold junction at e
  simp only [hz] at e
  rcases hit_or e with e|e
  · rcases hit_or e with e|e
    · rcases hit_or e with e|e
      · exact pick_path ha e
      · exact pick_path hb e
    have b0 := third_choose (f:=slot s M H P code c 2) hk e
    exact pick_path hc b0
  · rcases hit_cond e with ⟨_,e⟩|⟨_,e⟩
    · simp at e
    · exact ih _ e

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

theorem frame_data { P H A B C m a b c i j k : ℕ}
    (g : FrameInput P H A B C) (hm : 0 < m)
    (hm' : 3*(m*3) ∣ 729)
    (a0 : A%(m*3)=a) (b0 : B%(m*3)=b) (c0 : C%(m*3)=c)
    (a1 : A%(m*3*3)=a+m*3*i) (b1 : B%(m*3*3)=b+m*3*j)
    (c1 : C%(m*3*3)=c+m*3*k) :
    baseH a b c+m*((i+j+k)%3) ≡ H [MOD m*3] ∧
    P ≡ baseP a b c (m*3) [MOD m*3] := by
  let M := m*3
  have pos : 0<M := by unfold M; positivity
  have dd : M ∣ 729 := dvd_trans (dvd_mul_left M 3) hm'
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

theorem path_data {keys : List ℕ} {P H m M A a h p i : ℕ}
    (hr : A ∈ keys)
    (hm : M=3^m) (lm : m≤5)
    (a0 : A%M=a) (a1 : A%(M*3)=a+M*i)
    (hh : h ≡ H [MOD M]) (hp : P ≡ p [MOD M]) :
    Path keys H P M M (a+M*i) ((h+M-a)%M) p := by
  refine ⟨⟨m,hm⟩,⟨m,hm,lm⟩,A,hr,by rw [mul_comm 3]; exact a1,hp,?_⟩
  have ra : a ≡ A [MOD M] := a0 ▸ Nat.mod_modEq A M
  refine hh.symm.trans (Nat.ModEq.trans ?_ (ra.add (Nat.mod_modEq (h+M-a) M).symm))
  have la : a<M := a0 ▸ Nat.mod_lt _ (by rw [hm]; positivity)
  rw [Nat.add_sub_of_le (la.le.trans (Nat.le_add_left M h))]
  simpa only [add_zero] using ((Nat.modEq_zero_iff_dvd.mpr (dvd_refl M)).add_left h).symm

private theorem select_group {s : Bundle} {fuel m a b c idx bit x : ℕ} (hx : x<3)
    (hit : (frame s (fuel+1) m a b c idx).testBit bit) :
    ∃ code, (group s (frame s fuel (m*3)) a b c (m*3)
      (baseH a b c + m*x) (baseP a b c (m*3)) x code).testBit bit = true := by
  let code := fetch s.frames 1350 (idx-1)
  let f := group s (frame s fuel (m*3)) a b c (m*3)
  let ph := baseH a b c
  let p := baseP a b c (m*3)
  change (f ph p 0 code &&& f (ph+m) p 1 (code >>> 450) &&&
           f (ph+2*m) p 2 (code >>> 900)).testBit bit = true at hit
  obtain ⟨u,h2⟩ := hit_and hit
  obtain ⟨h0,h1⟩ := hit_and u
  interval_cases x
  · rw [mul_zero,add_zero]
    exact ⟨_,h0⟩
  · rw [mul_one]
    exact ⟨_,h1⟩
  · rw [mul_comm m 2]
    exact ⟨_,h2⟩

theorem choose_frame {P H A B C : ℕ} {s : Bundle}
    {bit fuel k m a b c idx : ℕ} (g : FrameInput P H A B C)
    (hm : m=3^k) (lk : k+fuel≤5)
    (a0 : A%(m*3)=a) (b0 : B%(m*3)=b) (c0 : C%(m*3)=c)
    (hit : (frame s fuel m a b c idx).testBit bit) : Result s [A,B,C] H P bit := by
  induction fuel generalizing k m a b c idx with
  | zero =>
    change (0:ℕ).testBit bit = true at hit
    simp at hit
  | succ fuel ih =>
    have h : 0 < m := by rw [hm]; positivity
    have hp : 0 < m*3 := by positivity
    obtain ⟨i,hi,h1⟩ := digit A hp
    obtain ⟨j,hj,h2⟩ := digit B hp
    obtain ⟨l,hl,h3⟩ := digit C hp
    rw [a0] at h1
    rw [b0] at h2
    rw [c0] at h3
    have hm' : m*3=3^(k+1) := by rw [hm,pow_succ]
    have lm : k+1≤5 := by omega
    have hd : 3*(m*3) ∣ 729 := by
      rw [hm',mul_comm,← pow_succ]
      exact Nat.pow_dvd_pow 3 (by omega : k+1+1 ≤ 6)
    obtain ⟨hs,hp'⟩ := frame_data g h hd a0 b0 c0 h1 h2 h3
    have ha := path_data (keys:=[A,B,C]) (A:=A) (by simp) hm' lm a0 h1 hs hp'
    have hb := path_data (keys:=[A,B,C]) (A:=B) (by simp) hm' lm b0 h2 hs hp'
    have hc := path_data (keys:=[A,B,C]) (A:=C) (by simp) hm' lm c0 h3 hs hp'
    obtain ⟨_,e⟩ := select_group (Nat.mod_lt (i+j+l) (by decide : 0<3)) hit
    apply pick_group e hi hj hl (by omega) ha hb hc
    intro z hz
    exact ih hm' (by omega) h1 h2 h3 hz

private theorem initial_path {keys : List ℕ} {P H A a : ℕ}
    (hr : A ∈ keys) (e : A%3=a) : Path keys H P 1 1 a 0 0 :=
  ⟨⟨0,rfl⟩,⟨0,rfl,by decide⟩,A,hr,e,Nat.modEq_one,Nat.modEq_one⟩

theorem select_high {s : Bundle} {A B C P H bit : ℕ}
    (g : FrameInput P H A B C) (hit : (verdict s).testBit bit) :
    Result s [A,B,C] H P bit := by
  unfold verdict at hit
  rcases hit_or hit with h|h
  · rcases hit_or h with h|h
    · rcases hit_or h with h|h
      · exact pick_path (initial_path (A:=A) (by simp) g.a0) h
      · exact pick_path (initial_path (A:=B) (by simp) g.b1) h
    · exact pick_path (initial_path (A:=C) (by simp) g.c2) h
  rcases hit_cond h with ⟨_,h⟩|⟨_,h⟩
  · simp at h
  exact choose_frame (k:=0) (m:=1) (fuel:=5) g rfl (by decide) g.a0 g.b1 g.c2 h

/-- With independent lifts of three prefixes, failure at one lift of
each prefix would produce a triple with no successful component. -/
theorem prefix_choice (A B C : ℕ) {G : ℕ → Prop}
    (pick : ∀ a b c : ℕ, a<3^19 → b<3^19 → c<3^19 →
      a%729=A → b%729=B → c%729=C → ∃ r ∈ [a,b,c], G r) :
    ∃ L ∈ [A,B,C], ∀ R : ℕ, R<3^19 → R%729=L → G R := by
  classical
  by_contra missing
  have bad (L : ℕ) (mem : L ∈ [A,B,C]) : ∃ R : ℕ, R<3^19 ∧ R%729=L ∧ ¬G R := by
    by_contra! no
    exact missing ⟨L,mem,no⟩
  obtain ⟨a,ha,ea,na⟩ := bad A (by simp)
  obtain ⟨b,hb,eb,nb⟩ := bad B (by simp)
  obtain ⟨c,hc,ec,nc⟩ := bad C (by simp)
  obtain ⟨r,hr,yes⟩ := pick a b c ha hb hc ea eb ec
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact na yes
  · exact nb yes
  · exact nc yes

theorem extend_three {A B C a b c : ℕ} (ha : a%729=A) (hb : b%729=B) (hc : c%729=C)
    (a0 : A%3=0) (b1 : B%3=1) (c2 : C%3=2) :
    let H:=(A+B+C)/3
    ∃ P, FrameInput P H a b c ∧ 2*(A*B+A*C+B*C) ≡ P+6*H^2 [MOD 729] := by
  intro H
  let P := 2*(A*B+A*C+B*C)+728*(6*H^2)
  have quad : 2*(A*B+A*C+B*C) ≡ P+6*H^2 [MOD 729] := by
    rw [show P+6*H^2=2*(A*B+A*C+B*C)+729*(6*H^2) by unfold P; ring]
    simpa only [add_zero] using
      ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 729 (6*H^2))).add_left
        (2*(A*B+A*C+B*C))).symm
  have aa : a ≡ A [MOD 729] := ha ▸ (Nat.mod_modEq a 729).symm
  have bb : b ≡ B [MOD 729] := hb ▸ (Nat.mod_modEq b 729).symm
  have cc : c ≡ C [MOD 729] := hc ▸ (Nat.mod_modEq c 729).symm
  have eq : 3*H=A+B+C := Nat.mul_div_cancel' (by omega)
  refine ⟨P,⟨?_,?_,?_,?_,?_⟩,quad⟩
  · exact Eq.trans (show a%3=A%3 from aa.of_dvd (by decide)) a0
  · exact Eq.trans (show b%3=B%3 from bb.of_dvd (by decide)) b1
  · exact Eq.trans (show c%3=C%3 from cc.of_dvd (by decide)) c2
  · rw [eq]; exact (aa.add bb).add cc
  · exact ((((aa.mul bb).add (aa.mul cc)).add (bb.mul cc)).mul_left 2).trans quad

end PollockBranches

set_option maxHeartbeats 5000000


theorem PollockPacking.byTiles : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1.H3 := by
  intro y z S X E D A B C hy hy' hz h5' _ _ der _ _ _ a0 b1 c2 H
  have h5 : S%5 ≠ 0 := by omega
  refine PollockBranches.prefix_choice A B C ?_
  intro ar br cr _ _ _ ea eb ec
  obtain ⟨P,g,quad⟩ := PollockBranches.extend_three ea eb ec a0 b1 c2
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
    PollockBranches.select_high g (included_bit yes bit)
  obtain ⟨adm,reg,binary,five⟩ := allowed_sound inside deriv pos lt hit
  obtain ⟨d1,d2,pass2⟩ := PollockProfile.binary adm binary
  obtain ⟨t,ht,pass5⟩ := pass_five adm st five
  obtain ⟨R,memR,j,T,hj,mark,hn,ht',hp,hH,pass3⟩ :=
    PollockBranches.read_path arm adm ok
  have qrel := (quad.of_dvd (show 3^j ∣ 729 from Nat.pow_dvd_pow 3
    (show j≤6 by omega))).trans (hp.add_right (6*H^2))
  refine ⟨R,memR,?_⟩
  rw [shift,mul_comm (nj wd)] at reg
  obtain ⟨ap,lf,lg,li,wf,wg,wi',c,lo,eq,low,high⟩ := reg
  let f := (chosen wd).f
  refine ⟨wi wd,vi wd,bex wd,nj wd,c,f.1,f.2.1,f.2.2,fmin f,prec wd,j,binTarget wd,
    m,t,T,Y,p,scale_eq adm.dyadic,adm.triadic,adm.parity,adm.prec_le,hj,d1,d2,
    lo,eq,ap,lf,lg,li,wf,wg,wi',low,high,pass2,hn,ht',qrel,hH,pass3,pass5,?_⟩
  have accept : Accepts (chosen wd) (prec wd) j (binTarget wd) m t :=
    ⟨adm.mark,mark,ht⟩
  obtain ⟨sub,⟨inList,hdiv,ha,hb,hc⟩,two,three,five'⟩ :=
    PollockProfile.uniform_substitution hj adm.prec_le accept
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



-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H1
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Weigh the largest available disjoint ternary residue classes.

namespace PollockDiscs

open Finset

def disc (a : ℕ × ℕ) : Finset ℕ := (range (3^19)).filter fun r => r%3^a.1=a.2

theorem disc_mem {r : ℕ} {a : ℕ × ℕ} :
    r ∈ disc a ↔ r<3^19 ∧ r%3^a.1=a.2 := by
  simp [disc]

theorem size_disc (a : ℕ × ℕ) (ha : a.1 ≤ 19) (hr : a.2<3^a.1) :
    (disc a).card=3^(19-a.1) := by
  let m := 3^a.1
  let n := 3^(19-a.1)
  let f := fun k : ℕ => a.2+m*k
  have pos : 0 < m := by unfold m; positivity
  have key : m*n=3^19 := by
    unfold m n
    rw [← pow_add, Nat.add_sub_of_le ha]
  have bij : Function.Injective f := by
    intro i j eq
    exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)
  have eq : disc a = (range n).image f := by
    ext r
    rw [disc_mem, mem_image]
    constructor
    · rintro ⟨h,s⟩
      refine ⟨r/m, mem_range.mpr ?_,?_⟩
      · apply (Nat.div_lt_iff_lt_mul pos).mpr
        rwa [mul_comm,key]
      · change r%m=a.2 at s
        exact (congrArg (fun x => x+m*(r/m)) s.symm).trans (Nat.mod_add_div r m)
    · rintro ⟨k,h,rfl⟩
      rw [mem_range] at h
      refine ⟨?_,?_⟩
      · change a.2+m*k<3^19
        have a1 : a.2+m*k < m*(k+1) := by
          rw [mul_add,mul_one,add_comm]
          exact Nat.add_lt_add_left hr _
        exact a1.trans_le ((Nat.mul_le_mul_left m h).trans_eq key)
      · change (a.2+m*k)%m=a.2
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [eq,card_image_of_injective _ bij,card_range]

theorem prefix_mod {a b u : ℕ} (h : a≤b) :
    u % 3^b % 3^a = u % 3^a :=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 h)

theorem measure {L : ℕ} {F : Finset (ℕ × ℕ)} (hl : L<729)
    (valid : ∀ a ∈ F, 6≤a.1 ∧ a.1≤19 ∧ a.2<3^a.1 ∧ a.2%729=L)
    (free : ∀ a ∈ F, ∀ b ∈ F, a.1≤b.1 → b.2%3^a.1=a.2 → a=b) :
    F.biUnion disc = disc (6,L) ↔ ∑ a ∈ F, 3^(19-a.1) = (3:ℕ)^13 := by
  have sub : F.biUnion disc ⊆ disc (6,L) := by
    intro r hr
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp hr
    obtain ⟨lt,z⟩ := disc_mem.mp h
    obtain ⟨ge,_,_,e⟩ := valid a ha
    exact disc_mem.mpr ⟨lt, (prefix_mod (u:=r) ge).symm.trans
      ((congrArg (fun v => v%729) z).trans e)⟩
  have apart : (F : Set (ℕ × ℕ)).PairwiseDisjoint disc := by
    intro a ha b hb ne
    refine disjoint_left.mpr ?_
    intro r x y
    have i := (disc_mem.mp x).2
    have j := (disc_mem.mp y).2
    apply ne
    rcases le_total a.1 b.1 with u|u
    · exact free a ha b hb u (by rw [← j,prefix_mod u,i])
    · exact (free b hb a ha u (by rw [← i,prefix_mod u,j])).symm
  have size : (F.biUnion disc).card = ∑ a ∈ F, 3^(19-a.1) := by
    rw [card_biUnion apart]
    exact sum_congr rfl fun a ha => size_disc a (valid a ha).2.1 (valid a ha).2.2.1
  have total : (disc (6,L)).card=3^13 := size_disc (6,L) (by decide : (6:ℕ)≤19) hl
  rw [← size,← total]
  exact ⟨congrArg Finset.card,fun h => eq_of_subset_of_card_le sub h.ge⟩

end PollockDiscs

open PollockDiscs in
set_option maxHeartbeats 3000000 in
theorem PollockPacking.step1 : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro L W hl stable
  classical
  constructor
  · intro covers
    let fits : (ℕ × ℕ) → Prop := fun a =>
      6≤a.1 ∧ a.1≤19 ∧ a.2<3^a.1 ∧ a.2%729=L ∧ W a.1 a.2 ∧
        ∀ t : ℕ, 6≤t → t<a.1 → ¬ W t a.2
    let F := ((Finset.range 20) ×ˢ (Finset.range (3^19))).filter fits
    have fit {a : ℕ × ℕ} (h : a∈F) : fits a := (Finset.mem_filter.mp h).2
    have small : ∀ a ∈ F, 6≤a.1 ∧ a.1≤19 ∧ a.2<3^a.1 ∧ a.2%729=L := by
      intro a ha
      obtain ⟨g,h,i,j,_⟩ := fit ha
      exact ⟨g,h,i,j⟩
    have free : ∀ a ∈ F, ∀ b ∈ F, a.1≤b.1 → b.2%3^a.1=a.2 → a=b := by
      intro a ha b hb le e
      obtain ⟨ge,lt,_,_,yes,_⟩ := fit ha
      obtain ⟨_,_,eb,_,_,first⟩ := fit hb
      rcases le.eq_or_lt with f|f
      · rw [f,Nat.mod_eq_of_lt eb] at e
        exact Prod.ext f e.symm
      · have cong : a.2 ≡ b.2 [MOD 3^a.1] := by
          rw [← e]
          exact Nat.mod_modEq _ _
        exact (first a.1 ge f (stable _ _ _ lt cong yes)).elim
    refine ⟨F,fun a ha => ⟨(fit ha).1,(fit ha).2.1,(fit ha).2.2.1,
      (fit ha).2.2.2.1,(fit ha).2.2.2.2.1⟩,free,(measure hl small free).mp ?_⟩
    ext u
    rw [Finset.mem_biUnion,disc_mem]
    constructor
    · rintro ⟨a,ha,h⟩
      obtain ⟨ge,_,_,l⟩ := small a ha
      obtain ⟨lt,z⟩ := disc_mem.mp h
      exact ⟨lt,(prefix_mod (u:=u) ge).symm.trans ((congrArg (fun v => v%729) z).trans l)⟩
    · rintro ⟨lt,e⟩
      have ex : ∃ t : ℕ, 6≤t ∧ t≤19 ∧ W t u := covers u lt e
      let t := Nat.find ex
      obtain ⟨(ge : 6≤t),le,ok⟩ := Nat.find_spec ex
      let r := u%3^t
      have hr : r<3^t := Nat.mod_lt _ (by positivity)
      have h : r<3^19 := hr.trans_le (Nat.pow_le_pow_right (by decide) le)
      have ru : r ≡ u [MOD 3^t] := Nat.mod_modEq _ _
      refine ⟨(t,r),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by change t<20; omega),Finset.mem_range.mpr h⟩,?_⟩,
        disc_mem.mpr ⟨lt,rfl⟩⟩
      refine ⟨ge,le,hr,(prefix_mod (u:=u) ge).trans e,stable t u r le ru.symm ok,?_⟩
      intro s gs st hs
      have sl : s≤19 := (show s<t from st).le.trans le
      exact Nat.find_min ex st ⟨gs,sl,stable s r u sl (ru.of_dvd (Nat.pow_dvd_pow 3 st.le)) hs⟩
  · rintro ⟨F,h,free,total⟩ u lt e
    have small : ∀ a ∈ F, 6≤a.1 ∧ a.1≤19 ∧ a.2<3^a.1 ∧ a.2%729=L := by
      intro a ha
      obtain ⟨g,x,y,z,_⟩ := h a ha
      exact ⟨g,x,y,z⟩
    have hu : u∈F.biUnion disc := by
      rw [(measure hl small free).mpr total]
      exact disc_mem.mpr ⟨lt,e⟩
    obtain ⟨a,ha,hit⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨ge,le,_,_,yes⟩ := h a ha
    refine ⟨a.1,ge,le,stable a.1 a.2 u le ?_ yes⟩
    rw [← (disc_mem.mp hit).2]
    exact Nat.mod_modEq _ _



-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H2
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Classify covers of three digits with prescribed sum modulo three.

namespace PollockPattern

def Success (d : ℕ) (U V W : ℕ → Prop) : Prop :=
  ∀ i j k : ℕ, i<3 → j<3 → k<3 → (i+j+k)%3=d → U i ∨ V j ∨ W k

def Pattern (d : ℕ) (P Q S : ℕ → Prop) : Prop :=
  (∀ i : ℕ, i<3 → P i) ∨
  ∃ i j : ℕ, i<3 ∧ j<3 ∧ (∀ k : ℕ, k<3 → k≠i → P k) ∧
    (∀ k : ℕ, k<3 → k≠j → Q k) ∧ S ((6+d-i-j)%3)

theorem shift {d : ℕ} {U V W : ℕ → Prop} (h : Success d U V W) : Success d V W U := by
  intro i j k lt l' l'' e
  rcases h k i j l'' lt l' (by omega) with p|q|r
  · exact .inr (.inr p)
  · exact .inl q
  · exact .inr (.inl r)

theorem use_pattern {d : ℕ} {U V W : ℕ → Prop} (h : Pattern d U V W) :
    Success d U V W := by
  intro i j k hi hj hk e
  rcases h with all|⟨u,v,hu,hv,au,av,hit⟩
  · exact Or.inl (all i hi)
  by_cases p : i=u
  · by_cases q : j=v
    · exact Or.inr (Or.inr ((show (6+d-u-v)%3=k by omega) ▸ hit))
    exact Or.inr (Or.inl (av j hj q))
  exact Or.inl (au i hi p)

abbrev Others (P : ℕ → Prop) (u : ℕ) := ∀ i : ℕ, i<3 → i≠u → P i

/- Two different failed digits in each of two rows would realize every
possible digit sum, even with the third digit held fixed. -/
set_option maxHeartbeats 2000000 in
private theorem sums : ∀ d u v w i j : Fin 3, u≠i → v≠j →
    (u.val+v.val+w.val)%3=d.val ∨ (i.val+v.val+w.val)%3=d.val ∨
    (u.val+j.val+w.val)%3=d.val ∨ (i.val+j.val+w.val)%3=d.val := by
  decide +kernel

theorem alternatives {d u v w : ℕ} {U V W : ℕ → Prop}
    (hd : d<3) (h : Success d U V W)
    (hu : u<3) (hv : v<3) (hw : w<3) (nu : ¬U u) (nv : ¬V v) (nw : ¬W w) :
    Others U u ∨ Others V v := by
  classical
  by_cases other : Others U u
  · exact .inl other
  unfold Others at other
  push Not at other
  obtain ⟨i,hi,di,ni⟩ := other
  refine .inr ?_
  intro j hj dj
  by_contra nj
  have fail (a b : ℕ) (ha : a<3) (hb : b<3) (na : ¬U a) (nb : ¬V b)
      (e : (a+b+w)%3=d) : False := by
    rcases h a b w ha hb hw e with p|q|r
    · exact na p
    · exact nb q
    · exact nw r
  rcases sums ⟨d,hd⟩ ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩ ⟨i,hi⟩ ⟨j,hj⟩
      (by intro e; exact di (congrArg Fin.val e.symm))
      (by intro e; exact dj (congrArg Fin.val e.symm)) with e|e|e|e
  · exact fail u v hu hv nu nv e
  · exact fail i v hi hv ni nv e
  · exact fail u j hu hj nu nj e
  · exact fail i j hi hj ni nj e

theorem pair {d i j : ℕ} {U V W : ℕ → Prop} (hd : d<3) (h : Success d U V W)
    (hi : i<3) (hj : j<3) (ni : ¬U i) (nj : ¬V j)
    (a : Others U i) (b : Others V j) : Pattern d U V W := by
  refine .inr ⟨i,j,hi,hj,a,b,?_⟩
  rcases h i j ((6+d-i-j)%3) hi hj (Nat.mod_lt _ (by decide)) (by omega) with p|q|r
  · exact (ni p).elim
  · exact (nj q).elim
  · exact r

end PollockPattern

open PollockPattern in
set_option maxHeartbeats 3000000 in
theorem PollockPacking.step2 : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro d U V W hd _
  change Success d U V W ↔ Pattern d U V W ∨ Pattern d V W U ∨ Pattern d W U V
  constructor
  · intro h
    by_cases u : ∀ i : ℕ, i<3 → U i
    · exact .inl (.inl u)
    by_cases v : ∀ i : ℕ, i<3 → V i
    · exact .inr (.inl (.inl v))
    by_cases w : ∀ i : ℕ, i<3 → W i
    · exact .inr (.inr (.inl w))
    push Not at u v w
    obtain ⟨i,hi,ni⟩ := u
    obtain ⟨j,hj,nj⟩ := v
    obtain ⟨k,hk,nk⟩ := w
    have A := pair hd h hi hj ni nj
    have B := pair hd (shift h) hj hk nj nk
    have C := pair hd (shift (shift h)) hk hi nk ni
    rcases alternatives hd h hi hj hk ni nj nk with a|b
    · rcases alternatives hd (shift h) hj hk hi nj nk ni with b|c
      · exact .inl (A a b)
      · exact .inr (.inr (C c a))
    · rcases alternatives hd (shift (shift h)) hk hi hj nk ni nj with c|a
      · exact .inr (.inl (B b c))
      · exact .inl (A a b)
  · rintro (a|b|c)
    · exact use_pattern a
    · exact shift (shift (use_pattern b))
    · exact shift (use_pattern c)

namespace OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1
set_option maxHeartbeats 7500000 in
theorem reconstruct : H1 → H2 → OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1.H3 → H3 := by
  intro weigh choose grid y z s x e D a b c d hy hu hz s5 x5 e5 sq ha hb hc a0 b1 c2 hd H Local G K
  let Good := fun L : ℕ =>
      ∃ F : Finset (ℕ × ℕ),
       (∀ a ∈ F, 6≤a.1 ∧ a.1≤19 ∧ a.2<3^a.1 ∧ a.2%729=L ∧ Local a.1 a.2) ∧
       (∀ a ∈ F, ∀ b ∈ F, a.1≤b.1 → b.2%3^a.1=a.2 → a=b) ∧
       ∑ a ∈ F, 3^(19-a.1) = (3:ℕ)^13
  have stable : ∀ t r u : ℕ, t≤19 → r ≡ u [MOD 3^t] → Local t r → Local t u := by
    rintro dep R S _ eq ⟨W,v,b',n,c',f,g,i',a',k',j',u,r,t,T,Y,P,depth,
      scale,b13,even,k8,j5,dv,dw,lo,ct,pa,af,ag,ai,wf,wg,wi,low,high,bin,
      rn,tt,quad,lin,tri,fifth,sub⟩
    have dm : 3*3^b'*3^j' ∣ 3^dep := by
      rw [← pow_succ',← pow_add]
      exact Nat.pow_dvd_pow 3 (by omega)
    have dj : 3^j' ∣ 3^dep := Nat.pow_dvd_pow 3 (by omega)
    refine ⟨W,v,b',n,c',f,g,i',a',k',j',u,r,t,T,Y,P,depth,scale,b13,even,k8,j5,dv,dw,
      lo,ct,pa,af,ag,ai,wf,wg,wi,low,high,bin,?_,tt,quad,?_,tri,fifth,sub⟩
    · exact rn.trans (((eq.of_dvd dm).mul_left v).add_right _)
    · exact lin.trans ((eq.of_dvd dj).add_right Y)
  apply (choose d (G a) (G b) (G c) hd).mp
  intro i j k hi hj hk sum
  let A := a+243*i
  let B := b+243*j
  let C := c+243*k
  have u : A<729 := by unfold A; omega
  have v : B<729 := by unfold B; omega
  have w : C<729 := by unfold C; omega
  obtain ⟨L,mem,all⟩ := grid y z s x e D A B C hy hu hz s5 x5 e5 sq u v w
    (by unfold A; omega) (by unfold B; omega) (by unfold C; omega)
  have opt : L=A ∨ L=B ∨ L=C := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using mem
  have l : L<729 := by omega
  have back : Good L := by
    apply (weigh L Local l stable).mp
    intro R hr pre
    obtain ⟨W,v',b',n,c',f,g,i',a',k',j',u',r,t,T,Y,P,scale,b13,even,k8,j5,dv,dw,
        lo,ct,pa,af,ag,ai,wf,wg,wi,low,high,bin,rn,tt,quad,lin,tri,fifth,sub⟩ :=
      all R hr pre
    have sm : H ≡ (A+B+C)/3 [MOD 243] := by
      have p := same_sum a b c i j k
      rw [sum] at p
      exact p
    have qd := same_pair a b c i j k
    obtain ⟨q1,l1⟩ := equal_input sm.symm qd.symm j' P Y R j5 quad lin
    exact ⟨max 6 (b'+1+j'), le_max_left _ _,by omega,
      W,v',b',n,c',f,g,i',a',k',j',u',r,t,T,Y,P,rfl,scale,b13,even,k8,j5,dv,dw,
      lo,ct,pa,af,ag,ai,wf,wg,wi,low,high,bin,rn,tt,q1,l1,tri,fifth,sub⟩
  rcases opt with h|h|h
  · left
    exact show Good A from (h ▸ back)
  · right; left
    exact show Good B from (h ▸ back)
  · right; right
    exact show Good C from (h ▸ back)

end OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1


theorem PollockPacking.packed : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
  exact OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1.reconstruct PollockPacking.step1 PollockPacking.step2 PollockPacking.byTiles

theorem PollockPacking.lift : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1.H3 := by
  exact OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1.main PollockPacking.step1 PollockPacking.step2 PollockPacking.packed

theorem PollockPacking.uniform : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1.H4 := by
  exact OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1.main PollockRoot.one PollockRoot.two PollockPacking.lift

theorem PollockPacking.residual : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1.H4 := by
  exact OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1.main PollockFixed.proof1 PollockFixed.proof2 PollockFixed.proof3 PollockPacking.uniform

theorem PollockPacking.cover : OMA.R_oeis_a282349_R1_H2_R1_H2_R2.H3 := by
  exact LtsAssembly.reduce_cover PollockPacking.residual

theorem PollockPacking.first : type_of% @OMA.S_oeis_a282349.main := by
  exact LtsAssembly.from_residual PollockPacking.residual

theorem PollockPacking.second : type_of% @OMA.S_oeis_a131280.main := by
  exact LtsAssembly.second_from_residual PollockPacking.residual
