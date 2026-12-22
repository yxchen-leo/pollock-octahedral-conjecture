import GridTwo
import GridFive
import GridArm
import GridPaper

/-!
One simultaneous substitution even though the quotient is normalized
by a square only at three. At two and five the quotient is unchanged.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


private theorem lift_residue {h : ℕ} {f : Triple} {d m r r' : ℕ}
    (a : Lifts h f d m r) (e : r' ≡ r [MOD m]) : Lifts h f d m r' := by
  intro t ht he
  exact a t ht (he.trans e)

theorem scaled_iff {h : ℕ} {f : Triple} {d m r : ℕ} (hd : 0 < d) (hm : m ∣ d) :
    Lifts h f d m r ↔ Profiles.AllLifts (h*f.1) (h*f.2.1) (h*f.2.2) d m r := by
  rw [Profiles.allLifts_iff hd hm]
  simp only [Lifts,mul_add,mul_assoc]

theorem local_square {e : Entry} {i j u r t m S : ℕ}
    (hs : Certified e) (hi : i ≤ 8) (hj : j ≤ 5) (accept : Accepts e i j u r t)
    (hu : m ≡ u [MOD 2^i]) (hr : m ≡ r*S^2 [MOD 3^j])
    (ht : m ≡ t [MOD 5]) (cp : Nat.Coprime S 3) : Local e m := by
  let a := ((S : ZMod 243)⁻¹).val
  have va : S*a ≡ 1 [MOD 243] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,Nat.cast_one]
    exact ZMod.mul_val_inv (cp.pow_right 5)
  have undo (x : ℕ) : x*S^2*a^2 ≡ x [MOD 243] := by
    rw [mul_assoc,← mul_pow]
    simpa only [one_pow,mul_one] using (va.pow 2).mul_left x
  obtain ⟨m',eg,eh⟩ := Nat.chineseRemainder (by decide : Nat.Coprime 1280 243) m (m*a^2)
  have hd : 3^j ∣ 243 := Nat.pow_dvd_pow 3 hj
  have z2 : m' ≡ m [MOD 256] := eg.of_dvd (by decide)
  have z5 : m' ≡ m [MOD 5] := eg.of_dvd (by decide)
  have z3 : m' ≡ r [MOD 3^j] :=
    ((eh.of_dvd hd).trans (hr.mul_right (a^2))).trans ((undo r).of_dvd hd)
  obtain ⟨s,h0,h2,h3,h5⟩ := hs i j u r t m' hi hj accept
    ((z2.of_dvd (Nat.pow_dvd_pow 2 hi)).trans hu) z3 (z5.trans ht)
  refine ⟨s,h0,lift_residue h2 z2.symm,?_,lift_residue h5 z5.symm⟩
  have e3 : m'*S^2 ≡ m [MOD 243] := by
    refine (eh.mul_right (S^2)).trans ?_
    rw [mul_right_comm]
    exact undo _
  refine lift_residue ?_ e3.symm
  have hd' : 243 ∣ 2187 := by decide
  rw [scaled_iff (by decide) hd'] at h3 ⊢
  exact (Profiles.square_unit hd' (show Nat.Coprime S 2187 from cp.pow_right 7)).mpr h3

theorem point_of_scaled_tests {e : Entry} {W v b n y z S X E i j u r t : ℕ}
    (cp : Nat.Coprime (33554432*S) 3) (hv : W*v=33554432) (hb : b ≤ 13)
    (limit : fmax e.f ≤ 240) (hreg : Region e.f (fmin e.f) (W*3^b) (W*n) y z)
    (hs : Certified e) (hi : i ≤ 8) (hj : j ≤ 5) (accept : Accepts e i j u r t)
    (h2 : Pass e.f (3^b) n v (W*S) X E (4*2^i) u)
    (h3 : Pass e.f (3^b) n v (W*S) X E (3*3^b*3^j) (r*(33554432*S)^2))
    (h5 : Pass e.f (3^b) n v (W*S) X E 5 t) : PaperPoint y z S X E := by
  obtain ⟨m,hm,eq,d2,d3,d5⟩ := join_residues hi hj h2 h3 h5
  have loc := local_square hs hi hj accept d2 d3 d5 cp
  have hd : W*3^b ∣ 53496602689536 :=
    Nat.mul_dvd_mul (show W ∣ 33554432 from ⟨v,hv.symm⟩) (Nat.pow_dvd_pow 3 hb)
  exact ⟨e,W*3^b,W*n,m,Nat.pos_of_dvd_of_pos hd (by decide),hd,limit,hreg,
    hm,restore_scale (f:=e.f) hv eq,loc⟩


theorem finish_word {wd y z S X E e x s cap K r Y p m : ℕ}
    (heven : S%2=0) (h3 : S%3≠0) (st : Fifth S X E e x s)
    (h : Admitted wd) (geom : Region (chosen wd).f (fmin (chosen wd).f) (scale wd) (shift wd) y z)
    (bin : 6*X^2+1 ≡ da wd [MOD 2^dp wd])
    (hit : (fiveSet wd).testBit (state5 e x s))
    (arm : Arm S X E cap K r Y p) (test : test3 wd cap K r Y p m) :
    PaperPoint y z S X E := by
  obtain ⟨t,ht,pass5⟩ := pass_five h st hit
  obtain ⟨j,hj,hj',pass3⟩ := arm_pass arm h test
  have cp : Nat.Coprime (33554432*S) 3 := by
    apply (by decide : Nat.Coprime 33554432 3).mul_left
    rcases Nat.coprime_or_dvd_of_prime Nat.prime_three S with hp|hp
    · exact hp.symm
    exact (h3 (Nat.mod_eq_zero_of_dvd hp)).elim
  rw [shift,mul_comm (nj wd)] at geom
  exact point_of_scaled_tests cp (scale_eq h.dyadic) h.triadic (chosen_limit wd) geom (chosen_certified wd)
    h.prec_le hj ⟨h.mark,hj',ht⟩ (pass_two h heven bin E) pass3 pass5

end Octahedral.Grid
