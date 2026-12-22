import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1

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

theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1.H1 := by
  intro S X E hs
  obtain ⟨P,H,a,b,c,w⟩ := PollockCubic.choose_roots (S:=S) (by omega) X E
  refine ⟨P,H,a,b,c,w.inv,w.fixed,w.a0,w.b1,w.c2,w.sum,w.quad,?_⟩
  intro r mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact w.ra
  · exact w.rb
  · exact w.rc
