import GridFiveCheck
import GridDecode

/-!
At five, normalize R S to 1 or 2 by the same sign change as X.
The table uses j/v and q/v. Multiplication by v restores the exact
quotient test of GridPoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer

structure Fifth (S X E e x s : ℕ) : Prop where
  he : e < 5
  hx : x < 5
  h1 : 0 < s
  h2 : s ≤ 2
  same : (e : ZMod 5) = E
  sign : ((x : ZMod 5) = X ∧ (s : ZMod 5) = 33554432*S) ∨
    ((x : ZMod 5) = -(X : ZMod 5) ∧ (s : ZMod 5) = -((33554432 : ZMod 5)*S))

theorem choose_fifth {S : ℕ} (h : S%5 ≠ 0) (X E : ℕ) :
    ∃ e x s : ℕ, Fifth S X E e x s := by
  let t := 33554432*S%5
  have ct : (t : ZMod 5) = 33554432*S := by
    unfold t
    rw [ZMod.natCast_mod]
    push_cast
    rfl
  have ht : t < 5 := Nat.mod_lt _ (by decide)
  have hp : t ≠ 0 := by
    intro hz
    have hd := (show Nat.Prime 5 by decide).dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz)
    exact hd.elim (by decide : ¬ 5 ∣ 33554432) (fun e => h (Nat.mod_eq_zero_of_dvd e))
  by_cases h' : t ≤ 2
  · exact ⟨E%5,X%5,t, Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),
      Nat.pos_of_ne_zero hp,h',ZMod.natCast_mod ..,Or.inl ⟨ZMod.natCast_mod ..,ct⟩⟩
  · refine ⟨E%5,(-(X : ZMod 5)).val,5-t,Nat.mod_lt _ (by decide),ZMod.val_lt _,
      Nat.sub_pos_of_lt ht,(show ∀ a : ℕ, ¬ a ≤ 2 → 5-a ≤ 2 by omega) t h',ZMod.natCast_mod ..,Or.inr ⟨ZMod.natCast_zmod_val _,?_⟩⟩
    rw [Nat.cast_sub (Nat.le_of_lt ht),ZMod.natCast_self,ct,zero_sub]

def inv5 (d : ℕ) := (1 <<< (4-(d &&& 3)))%5

theorem inv5_ok (d : ℕ) : ((inv5 d : ℕ) : ZMod 5) * ↑(2^d : ℕ) = 1 := by
  unfold inv5
  rw [ZMod.natCast_mod,Nat.shiftLeft_eq,one_mul,
    show d &&& 3 = d%4 from Nat.and_two_pow_sub_one_eq_mod d 2,
    ← Nat.cast_mul,← pow_add]
  have e : 4-d%4+d=4*(d/4+1) := by omega
  rw [e,pow_mul,Nat.cast_pow,show ((↑(2^4 : ℕ)) : ZMod 5) = 1 by decide,one_pow]

private theorem restore_five {S X E e x s j g u d v w n q U D m : ℕ}
    (state : Fifth S X E e x s) (hv : w*v=33554432)
    (hj : (j : ZMod 5)*v=n) (hg : (g : ZMod 5)*v=q)
    (hu : (u : ZMod 5) = U*(g : ZMod 5)) (hd : (d : ZMod 5) = D*(g : ZMod 5)^3)
    (eq : left5 j x s%5 = (right5 j u d e x s + 12*g*m)%5) :
    n*(6*X^2+1)+2*n^3*(w*S)^2 ≡ 24*v*E+6*X*n^2*(w*S)+4*D*q^3*(w*S)^2+2*U*q+
      12*q*m [MOD 5] := by
  have hw : (w : ZMod 5)*v = 33554432 := by
    rw [← Nat.cast_mul,hv]
    rfl
  have he : j*(6*(x : ZMod 5)*x+1)+2*j*j*j*s*s =
      24*e+6*(x : ZMod 5)*j*j*s+4*d*s*s+2*u+12*g*m := by
    have h := (ZMod.natCast_eq_natCast_iff ..).mpr
      (show j*(6*x*x+1)+2*j*j*j*s*s ≡ 24*e+6*x*j*j*s+4*d*s*s+2*u+12*g*m [MOD 5] from eq)
    push_cast at h
    exact h
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  rw [← hj,← hg]
  calc
    _ = v * (j*(6*(x : ZMod 5)*x+1)+2*j*j*j*s*s) := by
      rcases state.sign with c|c <;> rw [c.1,c.2,← hw] <;> ring
    _ = v * (24*e+6*(x : ZMod 5)*j*j*s+4*d*s*s+2*u+12*g*m) := by rw [he]
    _ = _ := by
      rw [state.same,hu,hd]
      rcases state.sign with c|c <;> rw [c.1,c.2,← hw] <;> ring

theorem pass_five {wd S X E e x s : ℕ} (h : Admitted wd)
    (st : Fifth S X E e x s) (hit : (fiveSet wd).testBit (state5 e x s)) :
    ∃ m : ℕ, (chosen wd).five.testBit (m%5) ∧
      Pass (chosen wd).f (qi wd) (nj wd) (vi wd) (wi wd*S) X E 5 m := by
  let a := inv5 (dex wd)
  let g := qi wd*a%5
  let j := nj wd*a%5
  let u := uSum wd*g%5
  let d := dSum wd*g*g*g%5
  have hh : (tab5 (item wd >>> 927) j g u d).testBit (state5 e x s) := hit
  rw [h.b5] at hh
  have aux (n : ℕ) : (↑(n*a%5) : ZMod 5) * vi wd = n := by
    rw [ZMod.natCast_mod,Nat.cast_mul,mul_assoc,show (a : ZMod 5)*vi wd=1 from inv5_ok _,mul_one]
  have hg : 0 < g := by
    by_contra! hg
    have hn := aux (qi wd)
    change (g : ZMod 5)*vi wd=qi wd at hn
    have ez : g=0 := by omega
    rw [ez,Nat.cast_zero,zero_mul] at hn
    have unit : IsUnit ((qi wd : ℕ) : ZMod 5) :=
      (ZMod.isUnit_iff_coprime ..).mpr ((show Nat.Coprime 3 5 by decide).pow_left _)
    let _ : Nontrivial (ZMod 5) := ⟨⟨0,1,by decide⟩⟩
    exact unit.ne_zero hn.symm
  obtain ⟨m,hm,hp⟩ := five_verified h.kinds (by unfold j; exact Nat.mod_lt _ (by decide))
    hg (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    st.he st.hx st.h1 st.h2 hh
  refine ⟨m,hm,restore_five (U:=tot (chosen wd).f) (D:=cubes (chosen wd).f)
    st (scale_eq h.dyadic) (aux _) (aux _) ?_ ?_ hp⟩
  · change (u : ZMod 5) = _ * g
    dsimp only [u]
    rw [ZMod.natCast_mod,Nat.cast_mul,h.u]
  · change (d : ZMod 5) = _ * (g : ZMod 5)^3
    dsimp only [d]
    rw [ZMod.natCast_mod,h.d]
    push_cast
    ring

end Octahedral.Grid
