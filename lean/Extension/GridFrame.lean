import GridCoefficients
import GridBranch

/-!
Coverage of all rooted frames. Induction follows the actual digits,
choosing one of the three sums and one of the nine compatible triples.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer

set_option maxRecDepth 8192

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

theorem frame_sound {S X E P H A B C : ℕ} {s : Bundle}
    {bit fuel k m a b c idx : ℕ} (g : Roots S X E P H A B C)
    (hm : m=3^k) (lk : k+fuel≤5)
    (a0 : A%(m*3)=a) (b0 : B%(m*3)=b) (c0 : C%(m*3)=c)
    (hit : (frame s fuel m a b c idx).testBit bit) : Witness s S X E bit := by
  induction fuel generalizing k m a b c idx with
  | zero =>
    change (0:ℕ).testBit bit = true at hit
    simp at hit
  | succ fuel ih =>
    have h : 0<m := by rw [hm]; positivity
    have hp : 0<m*3 := by positivity
    obtain ⟨i,hi,h1⟩ := digit A hp
    obtain ⟨j,hj,h2⟩ := digit B hp
    obtain ⟨l,hl,h3⟩ := digit C hp
    rw [a0] at h1
    rw [b0] at h2
    rw [c0] at h3
    have hm' : m*3=3^(k+1) := by rw [hm,pow_succ]
    have lm : k+1≤5 := by omega
    have hd : 3*(m*3) ∣ modulus3 := by
      rw [hm',mul_comm,← pow_succ]
      exact Nat.pow_dvd_pow 3 (by omega : k+1+1 ≤ 19)
    obtain ⟨hs,hp'⟩ := frame_digits g h hd a0 b0 c0 h1 h2 h3
    have ha := frame_arm g.inv g.fixed g.ra hm' lm a0 h1 hs hp'
    have hb := frame_arm g.inv g.fixed g.rb hm' lm b0 h2 hs hp'
    have hc := frame_arm g.inv g.fixed g.rc hm' lm c0 h3 hs hp'
    obtain ⟨_,e⟩ := select_group (Nat.mod_lt (i+j+l) (by decide : 0<3)) hit
    apply group_sound e hi hj hl (by omega) ha hb hc
    intro z hz
    exact ih hm' (by omega) h1 h2 h3 hz

private theorem first_arm {S X E P H A a : ℕ}
    (hu : P*(33554432*S)^2 ≡ 1 [MOD modulus3])
    (hx : H*(33554432*S) ≡ X [MOD modulus3])
    (hr : IsRoot P H E A) (e : A%3=a) :
    Arm S X E 1 1 a 0 0 :=
  ⟨⟨0,rfl⟩,⟨0,rfl,by decide⟩,A,H,P,hr,hu,hx,e,Nat.modEq_one,Nat.modEq_one⟩

theorem verdict_sound {s : Bundle} {S X E bit : ℕ}
    (h3 : S%3 ≠ 0) (hit : (verdict s).testBit bit) : Witness s S X E bit := by
  obtain ⟨P,H,A,B,C,g⟩ := choose_roots h3 X E
  unfold verdict at hit
  rcases hit_or hit with h|h
  · rcases hit_or h with h|h
    · rcases hit_or h with h|h
      · exact branch_sound (first_arm g.inv g.fixed g.ra g.a0) h
      · exact branch_sound (first_arm g.inv g.fixed g.rb g.b1) h
    · exact branch_sound (first_arm g.inv g.fixed g.rc g.c2) h
  rcases hit_cond h with ⟨_,h⟩|⟨_,h⟩
  · simp at h
  exact frame_sound (k:=0) (m:=1) (fuel:=5) g rfl (by decide) g.a0 g.b1 g.c2 h

end Octahedral.Grid
