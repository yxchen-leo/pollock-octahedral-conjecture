import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1

-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H1
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Arbitrary nonnegative scale and valuation. For each of the 95 ternary
-- forms, a leading unit can be represented with three coordinates bounded
-- by 8, 4 and 10 at 2, 3 and 5 respectively after extracting a common
-- power of the prime. The examples at the end prove sharpness for the
-- individual unit targets. This file makes no assumption on the grid.
-- Bit shifts adapted from my LocalMasks.lean for the finite cover.
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture/blob/c9161badfe6f92b82673feec461b2530fe56837d/lean/Extension/LocalMasks.lean

namespace PollockBox

/-- Three successive shifts of a bit set compute sums of squares with
specified coefficients. The filters mark coordinates prime to p when
testing whether a zero can be primitive. -/
def shifts (m a b : ℕ) (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => let prev := shifts m a b f k
           bif f k then prev ||| (b <<< (a*k^2%m)) else prev

theorem liftBit {m a b n i : ℕ} {f : ℕ → Bool} (h : (shifts m a b f n).testBit i) :
    ∃ x t : ℕ, x<n ∧ f x ∧ b.testBit t ∧ t + a*x^2 ≡ i [MOD m] := by
  induction n with
  | zero => simp [shifts] at h
  | succ n ih =>
    have before (h' : (shifts m a b f n).testBit i) :
        ∃ x t : ℕ, x<n+1 ∧ f x ∧ b.testBit t ∧ t + a*x^2 ≡ i [MOD m] := by
      obtain ⟨x,t,lt,fx,hb,eq⟩ := ih h'
      exact ⟨x,t,Nat.lt_succ_of_lt lt,fx,hb,eq⟩
    cases eq : f n with
    | false => apply before; simpa only [shifts,eq,cond_false] using h
    | true =>
      simp only [shifts,eq,cond_true,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact before h
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      refine ⟨n,i-(a*n^2%m),lt_add_one _,eq,h.2,?_⟩
      exact ((Nat.mod_modEq _ m).symm.add_left (i-(a*n^2%m))).trans
        (by rw [Nat.sub_add_cancel h.1])

theorem putBit {m a b n i x : ℕ} {f : ℕ → Bool} (h : b.testBit i)
    (lt : x<n) (ok : f x) : (shifts m a b f n).testBit (i+a*x^2%m) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hx : x=n
    · subst x
      simp only [shifts,ok,cond_true,Nat.testBit_or,Bool.or_eq_true]
      right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel]
      exact ⟨Nat.le_add_left _ _,h⟩
    have hi := ih (by omega)
    cases eq : f n with
    | false => simpa only [shifts,eq,cond_false] using hi
    | true =>
      simp only [shifts,eq,cond_true,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inl hi

def mask (A B C m n : ℕ) (f g l : ℕ → Bool) : ℕ :=
  let bits := shifts m C (shifts m B (shifts m A 1 f n) g n) l n
  bits ||| (bits >>> m) ||| (bits >>> (2*m))

theorem mask_ok {A B C m n i : ℕ} {f g l : ℕ → Bool}
    (h : (mask A B C m n f g l).testBit i) :
    ∃ x y z : ℕ, x<n ∧ y<n ∧ z<n ∧
      A*x^2+B*y^2+C*z^2 ≡ i [MOD m] := by
  let bits := shifts m C (shifts m B (shifts m A 1 f n) g n) l n
  have take (j : ℕ) (hj : bits.testBit j) (eq : j ≡ i [MOD m]) :
      ∃ x y z : ℕ, x<n ∧ y<n ∧ z<n ∧
        A*x^2+B*y^2+C*z^2 ≡ i [MOD m] := by
    obtain ⟨z,r,lz,_,hb,ez⟩ := liftBit hj
    obtain ⟨y,s,ly,_,ha,ey⟩ := liftBit hb
    obtain ⟨x,t,lx,_,ho,ex⟩ := liftBit ha
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at ho
    rw [ho,zero_add] at ex
    exact ⟨x,y,z,lx,ly,lz,(((ex.add_right _).trans ey).add_right _).trans (ez.trans eq)⟩
  simp only [mask,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact take _ h (Nat.ModEq.refl _)
  · exact take _ h (by simp [Nat.ModEq])
  · exact take _ h (by rw [mul_comm 2]; simp [Nat.ModEq,Nat.add_mod])

set_option maxHeartbeats 1500000 in
theorem mask_has {A B C m i x y z : ℕ} {f g l : ℕ → Bool}
    (hi : i < m) (fx : f (x%m)) (gy : g (y%m)) (lz : l (z%m))
    (eq : A*x^2+B*y^2+C*z^2 ≡ i [MOD m]) :
    (mask A B C m m f g l).testBit i := by
  have mp : 0 < m := by omega
  let X := x%m
  let Y := y%m
  let Z := z%m
  let a := A*X^2%m
  let b := B*Y^2%m
  let c := C*Z^2%m
  have eb : a+b+c ≡ i [MOD m] := by
    have ea : a ≡ A*x^2 [MOD m] := (Nat.mod_modEq _ _).trans
      (((Nat.mod_modEq x m).pow 2).mul_left A)
    have ey : b ≡ B*y^2 [MOD m] := (Nat.mod_modEq _ _).trans
      (((Nat.mod_modEq y m).pow 2).mul_left B)
    have ez : c ≡ C*z^2 [MOD m] := (Nat.mod_modEq _ _).trans
      (((Nat.mod_modEq z m).pow 2).mul_left C)
    exact ((ea.add ey).add ez).trans eq
  let bits := shifts m C (shifts m B (shifts m A 1 f m) g m) l m
  have b0 : (1:ℕ).testBit 0 := by decide
  have bt : bits.testBit (a+b+c) := by
    have ax := putBit (m:=m) (a:=A) b0 (Nat.mod_lt x mp) fx
    rw [zero_add] at ax
    have by' := putBit (m:=m) (a:=B) ax (Nat.mod_lt y mp) gy
    exact putBit (m:=m) (a:=C) by' (Nat.mod_lt z mp) lz
  have small : (a+b+c)/m<3 := by
    apply (Nat.div_lt_iff_lt_mul mp).mpr
    have la : a < m := Nat.mod_lt _ mp
    have lb : b < m := Nat.mod_lt _ mp
    have lc : c < m := Nat.mod_lt _ mp
    omega
  have sum := Nat.mod_add_div (a+b+c) m
  rw [show (a+b+c)%m=i from Eq.trans eb (Nat.mod_eq_of_lt hi)] at sum
  simp only [mask,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
  have three (k : ℕ) (h : k<3) : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases three _ small with h|h|h
  · rw [h,mul_zero,add_zero] at sum
    left; left
    rw [sum]; exact bt
  · rw [h,mul_one] at sum
    left; right
    have e : m+i=a+b+c := by omega
    rw [e]; exact bt
  · rw [h] at sum
    right
    have e : 2*m+i=a+b+c := by omega
    rw [e]; exact bt


abbrev anyNat (_ : ℕ) := true

def regular (A B C m n : ℕ) :=
  mask A B C m n anyNat anyNat anyNat

def small (A B C p e L k u : ℕ) : Bool :=
  (List.range (k/2+1)).any fun n =>
    let i := k-2*n
    (regular A B C (p^(i+e)) (L+1)).testBit (p^i*u)

def units (p e : ℕ) (f : ℕ → Bool) :=
  (List.range (p^e)).all fun u => (u%p == 0) || f u

def smallOrImpossible (A B C p e L k : ℕ) :=
  units p e fun u =>
    let m := p^(k+e)
    small A B C p e L k u || !(regular A B C m m).testBit (p^k*u)

def anisotropic (A B C p d : ℕ) : Bool :=
  let m := p^d
  let unit := fun i : ℕ => (i%p != 0)
  !(mask A B C m m unit anyNat anyNat).testBit 0 &&
  !(mask A B C m m anyNat unit anyNat).testBit 0 &&
  !(mask A B C m m anyNat anyNat unit).testBit 0

/-- At all sufficiently high valuations either both parities have
small representatives, or a zero forces division of all coordinates. -/
def check (A B C p e L d : ℕ) :=
  decide (2 ≤ d) &&
  (List.range d).all (smallOrImpossible A B C p e L) &&
  ((units p e (small A B C p e L d) && units p e (small A B C p e L (d+1))) ||
   anisotropic A B C p d)

def Box (A B C p e L k u : ℕ) : Prop :=
  ∃ n x y z : ℕ, 2*n ≤ k ∧ x ≤ L ∧ y ≤ L ∧ z ≤ L ∧
    p^(2*n)*(A*x^2+B*y^2+C*z^2) ≡ p^k*u [MOD p^(k+e)]

theorem grow {A B C p e L k r u : ℕ}
    (h : Box A B C p e L k u) : Box A B C p e L (2*r+k) u := by
  obtain ⟨n,x,y,z,nk,a,b,c,q⟩ := h
  refine ⟨r+n,x,y,z,by omega,a,b,c,?_⟩
  rw [mul_add 2 r n, pow_add p (2*r) (2*n), pow_add p (2*r) k,
      add_assoc (2*r),pow_add p (2*r) (k+e),mul_assoc,mul_assoc (p^(2*r)) (p^k)]
  exact q.mul_left' _

theorem small_sound {A B C p e L k u : ℕ}
    (h : small A B C p e L k u) : Box A B C p e L k u := by
  obtain ⟨n,mem,ok⟩ := List.any_eq_true.mp h
  have nle := List.mem_range.mp mem
  obtain ⟨x,y,z,a,b,c,q⟩ := mask_ok ok
  have base : Box A B C p e L (k-2*n) u :=
    ⟨0,x,y,z,by omega,by omega,by omega,by omega,by simpa using q⟩
  have ans := grow (r:=n) base
  rwa [show 2*n+(k-2*n)=k by omega] at ans

theorem at_unit {p e u : ℕ} {f : ℕ → Bool}
    (h : units p e f) (hu : u<p^e) (unit : u%p≠0) : f u := by
  have a := List.all_eq_true.mp h u (List.mem_range.mpr hu)
  simpa [unit] using a

theorem descend {A B C p d x y z : ℕ}
    (hp : 0<p) (hd : 2≤d) (h : anisotropic A B C p d)
    (div : p^d ∣ A*x^2+B*y^2+C*z^2) : p∣x ∧ p∣y ∧ p∣z := by
  have mp := pow_pos hp d
  have md : p ∣ p^d := dvd_pow_self _ (by omega)
  let test := fun a : ℕ => (a%p != 0)
  have unit (a : ℕ) (na : ¬p∣a) : test (a%p^d) := by
    rw [Nat.dvd_iff_mod_eq_zero] at na
    simpa [test,Nat.mod_mod_of_dvd _ md] using na
  simp only [anisotropic,Bool.and_eq_true,Bool.not_eq_eq_eq_not] at h
  refine ⟨?_,?_,?_⟩
  · by_contra hx
    have bit := mask_has (g:=anyNat) (l:=anyNat) mp (unit x hx) rfl rfl div.modEq_zero_nat
    exact Bool.noConfusion (h.1.1.symm.trans bit)
  · by_contra hy
    have bit := mask_has (f:=anyNat) (l:=anyNat) mp rfl (unit y hy) rfl div.modEq_zero_nat
    exact Bool.noConfusion (h.1.2.symm.trans bit)
  · by_contra hz
    have bit := mask_has (f:=anyNat) (g:=anyNat) mp rfl rfl (unit z hz) div.modEq_zero_nat
    exact Bool.noConfusion (h.2.symm.trans bit)

set_option maxHeartbeats 1500000 in
theorem check_sound {A B C p e L d : ℕ}
    (hp : 0<p) (h : check A B C p e L d)
    (u : ℕ) (hu : u<p^e) (unit : u%p≠0)
    (k x y z : ℕ) (q : A*x^2+B*y^2+C*z^2 ≡ p^k*u [MOD p^(k+e)]) :
    Box A B C p e L k u := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd,base⟩,high⟩ := h
  induction k using Nat.strong_induction_on generalizing x y z with
  | h k ih =>
    by_cases low : k<d
    · have test := at_unit (List.all_eq_true.mp base k (List.mem_range.mpr low)) hu unit
      have lt : p^k*u < p^(k+e) := by
        rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hu (pow_pos hp _)
      have has := mask_has (f:=anyNat) (g:=anyNat) (l:=anyNat) lt rfl rfl rfl q
      apply small_sound
      simpa only [regular,has,Bool.not_true,Bool.or_false] using test
    rcases high with parity|noprim
    · have even : Box A B C p e L d u := small_sound (at_unit parity.1 hu unit)
      have odd : Box A B C p e L (d+1) u := small_sound (at_unit parity.2 hu unit)
      rcases (show k=2*((k-d)/2)+d ∨ k=2*((k-d)/2)+(d+1) by omega) with eq|eq
      · rw [eq]; exact grow even
      · rw [eq]; exact grow odd
    have div : p^d ∣ A*(x)^2+B*(y)^2+C*(z)^2 := (q.dvd_iff (pow_dvd_pow p (show d≤k+e by omega))).mpr
      (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) u)
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩ := descend hp hd noprim div
    have reduced : A*x^2+B*y^2+C*z^2 ≡ p^(k-2)*u [MOD p^(k-2+e)] := by
      apply Nat.ModEq.mul_left_cancel' (pow_ne_zero 2 hp.ne')
      rw [← mul_assoc,← pow_add,← pow_add,show 2+(k-2)=k by omega,
          show 2+(k-2+e)=k+e by omega]
      convert q using 1
      ring
    have ans := grow (r:=1) (ih (k-2) (by omega) x y z reduced)
    rwa [show 2*1+(k-2)=k by omega] at ans


/- The input scale is unrestricted. Factor the represented number
before restoring the scale, so a nonunit scale is harmless. -/
set_option maxHeartbeats 1500000 in
theorem scaled_iff {A B C p e L d h k u M : ℕ}
    (hp : Nat.Prime p) (he : 0<e) (hu : u%p≠0) (hm : L≤M)
    (hc : check A B C p e L d) :
    (∃ x y z : ℕ, h*(A*x^2+B*y^2+C*z^2) ≡ p^k*u [MOD p^(k+e)]) ↔
    ∃ n x y z : ℕ, 2*n ≤ k ∧ x ≤ M ∧ y ≤ M ∧ z ≤ M ∧
      h*p^(2*n)*(A*x^2+B*y^2+C*z^2) ≡ p^k*u [MOD p^(k+e)] := by
  constructor
  · rintro ⟨x,y,z,q⟩
    have nothigh : ¬p^(k+1) ∣ h*(A*x^2+B*y^2+C*z^2) := by
      intro bad
      have f := (q.dvd_iff (pow_dvd_pow p (show k+1≤k+e by omega))).mp bad
      rw [pow_succ] at f
      exact hu (Nat.dvd_iff_mod_eq_zero.mp ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).mp f))
    have hn : A*x^2+B*y^2+C*z^2 ≠ 0 := by
      intro zero
      exact nothigh (by rw [zero,mul_zero]; exact dvd_zero _)
    obtain ⟨j,v,nd,fac⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    rw [fac,← mul_assoc] at q nothigh
    have le : j≤k := by
      by_contra! gt
      exact nothigh (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow p gt) _) _)
    have div : p^k ∣ h*p^j :=
      ((hp.coprime_iff_not_dvd.mpr nd).pow_left k).dvd_of_dvd_mul_right
        ((q.dvd_iff (pow_dvd_pow p (Nat.le_add_right k e))).mpr (dvd_mul_right _ _))
    have unit : v%p^e%p ≠ 0 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ he.ne')]
      exact mt Nat.dvd_iff_mod_eq_zero.mpr nd
    have eq : A*x^2+B*y^2+C*z^2 ≡ p^j*(v%p^e) [MOD p^(j+e)] := by
      rw [fac,pow_add]
      exact (Nat.mod_modEq v (p^e)).symm.mul_left' (p^j)
    obtain ⟨r,a,b,c,rl,la,lb,lc,rep⟩ :=
      check_sound hp.pos hc _ (Nat.mod_lt _ (pow_pos hp.pos e)) unit j x y z eq
    have via := (rep.trans eq.symm).mul_left' h
    have changeMod : p^(k+e) ∣ h*p^(j+e) := by
      rw [pow_add,pow_add p j,← mul_assoc]
      exact Nat.mul_dvd_mul_right div _
    rw [fac,← mul_assoc h (p^(2*r)),← mul_assoc h (p^j)] at via
    exact ⟨r,a,b,c,rl.trans le,la.trans hm,lb.trans hm,lc.trans hm,(via.of_dvd changeMod).trans q⟩
  · rintro ⟨n,x,y,z,_,_,_,_,r⟩
    refine ⟨p^n*x,p^n*y,p^n*z,?_⟩
    rw [mul_comm 2 n,pow_mul] at r
    convert r using 1
    ring


/-- The four columns record the form code and the three descent
thresholds. The checker infers which high-valuation argument applies. -/
abbrev Row := ℕ × ℕ × ℕ × ℕ

def valid (r : Row) : Bool :=
  let A := r.1 / 145 / 49
  let B := r.1 / 145 % 49
  let C := r.1 % 145
  check A B C 2 3 8 r.2.1 && check A B C 3 1 4 r.2.2.1 &&
    check A B C 5 1 10 r.2.2.2

def rows : List Row := [
  (7251,2,2,2), (7252,3,2,2), (7253,2,2,2), (7254,4,2,2), (7255,2,2,2),
  (7256,2,2,2), (7258,5,2,2), (7259,2,2,2), (7262,2,2,2), (7266,6,2,2),
  (7274,2,2,2), (7397,4,2,2), (7398,3,2,2), (7399,5,2,2), (7400,2,2,2),
  (7401,4,2,2), (7403,6,2,2), (7405,2,2,2), (7411,7,2,2), (7427,8,2,2),
  (7543,2,2,2), (7544,2,2,2), (7546,3,2,2), (7549,2,3,2), (7550,3,2,2),
  (7552,2,2,2), (7558,3,2,2), (7570,3,2,2), (7576,2,3,2), (7689,4,2,2),
  (7691,2,2,2), (7693,5,2,2), (7697,2,2,2), (7701,6,2,2), (7709,2,2,2),
  (7721,4,2,2), (7835,2,2,2), (7838,2,2,2), (7840,2,2,2), (7855,2,2,2),
  (7870,2,2,2), (7981,2,2,2), (7984,2,3,2), (7991,4,2,2), (7993,4,2,2),
  (7999,3,2,2), (8273,6,2,2), (8281,7,2,2), (8289,6,2,2), (8297,8,2,2),
  (8305,3,2,2), (8329,9,2,2), (8419,2,2,2), (8422,2,3,2), (8434,2,3,2),
  (8585,4,2,2), (8857,2,2,2), (9441,6,2,2), (9449,4,2,2), (9473,4,2,2),
  (10609,3,2,2), (10657,6,2,2), (13025,6,2,2), (14209,4,3,2), (14503,2,2,2),
  (14648,2,2,2), (14651,4,2,2), (14653,3,2,2), (14654,3,2,2), (14657,2,2,2),
  (14663,2,3,2), (14693,4,2,2), (14941,4,2,2), (14945,2,2,2), (14950,3,2,2),
  (15089,4,2,2), (15095,4,2,2), (21754,2,2,2), (21758,2,2,2), (21899,2,2,2),
  (21907,2,2,2), (21931,2,3,2), (22483,3,2,2), (22487,2,2,2), (22499,6,2,2),
  (22523,4,2,2), (22547,3,3,2), (22795,4,2,2), (23683,4,2,2), (27235,6,2,2),
  (36410,3,2,2), (36709,6,2,2), (36725,3,2,2), (58169,6,2,2), (59039,6,2,2)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 150000000 in
theorem all_checked : rows.all valid = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem row_ok {A B C : ℕ} (bl : B<49) (cl : C<145)
    (member : (49*A+B)*145+C∈([1,1,1,1,1,2,1,3,4,8,123,1,1,1,1,2,2,6,16,116,1,2,3,1,2,6,12,6,113,2,2,4,4,8,12,114,3,2,15,15,111,3,7,2,6,274,8,8,8,8,24,90,3,12,151,272,584,8,24,1136,48,2368,1184,294,145,3,2,1,3,6,30,248,4,5,139,6,6659,4,141,8,24,552,4,12,24,24,248,888,3552,9175,299,16,21444,870].scanl Nat.add 7251)) :
    ∃ d₂ d₃ d₅, check A B C 2 3 8 d₂ ∧ check A B C 3 1 4 d₃ ∧ check A B C 5 1 10 d₅ := by
  have names : rows.map Prod.fst = ([1,1,1,1,1,2,1,3,4,8,123,1,1,1,1,2,2,6,16,116,1,2,3,1,2,6,12,6,113,2,2,4,4,8,12,114,3,2,15,15,111,3,7,2,6,274,8,8,8,8,24,90,3,12,151,272,584,8,24,1136,48,2368,1184,294,145,3,2,1,3,6,30,248,4,5,139,6,6659,4,141,8,24,552,4,12,24,24,248,888,3552,9175,299,16,21444,870].scanl Nat.add 7251) := by decide +kernel
  rw [← names] at member
  obtain ⟨⟨v,d₂,d₃,d₅⟩,ok,same⟩ := List.mem_map.mp member
  change v = (49*A+B)*145+C at same
  subst v
  have verdict := List.all_eq_true.mp all_checked _ ok
  simp only [valid,Bool.and_eq_true] at verdict
  rw [show ((49*A+B)*145+C)/145/49=A by omega,
      show ((49*A+B)*145+C)/145%49=B by omega,
      show ((49*A+B)*145+C)%145=C by omega] at verdict
  exact ⟨d₂,d₃,d₅,verdict.1.1,verdict.1.2,verdict.2⟩


/-- The three coordinate bounds cannot be decreased, even for scale one.
Each exclusion tests every smaller triple and every allowed exponent. -/
theorem sharp_two :
    (1*8^2+8*2^2+64*1^2 : ℕ) ≡ 2^5*5 [MOD 2^(5+3)] ∧
    ¬Box 1 8 64 2 3 7 5 5 := by
  refine ⟨by decide,?_⟩
  have no : ∀ n : Fin 3, ∀ x y z : Fin 8,
      ¬((2:ℕ)^(2*n.val)*(1*x.val^2+8*y.val^2+64*z.val^2) ≡ 2^5*5 [MOD 2^(5+3)]) := by
    decide +kernel
  rintro ⟨n,x,y,z,ne,hx,hy,hz,r⟩
  exact no ⟨n,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ r

theorem sharp_three :
    (1*3^2+4*3^2+36*4^2 : ℕ) ≡ 3^3*2 [MOD 3^(3+1)] ∧
    ¬Box 1 4 36 3 1 3 3 2 := by
  refine ⟨by decide,?_⟩
  have no : ∀ n : Fin 2, ∀ x y z : Fin 4,
      ¬((3:ℕ)^(2*n.val)*(1*x.val^2+4*y.val^2+36*z.val^2) ≡ 3^3*2 [MOD 3^(3+1)]) := by
    decide +kernel
  rintro ⟨n,x,y,z,ne,hx,hy,hz,r⟩
  exact no ⟨n,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ r

theorem sharp_five :
    (1*10^2+5*0^2+25*2^2 : ℕ) ≡ 5^2*3 [MOD 5^(2+1)] ∧
    ¬Box 1 5 25 5 1 9 2 3 := by
  refine ⟨by decide,?_⟩
  have no : ∀ n : Fin 2, ∀ x y z : Fin 10,
      ¬((5:ℕ)^(2*n.val)*(1*x.val^2+5*y.val^2+25*z.val^2) ≡ 5^2*3 [MOD 5^(2+1)]) := by
    decide +kernel
  rintro ⟨n,x,y,z,ne,hx,hy,hz,r⟩
  exact no ⟨n,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ r

end PollockBox

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro A B C bl cl member p h k u L primes unit cap
  obtain ⟨d₂,d₃,d₅,h₂,h₃,h₅⟩ := PollockBox.row_ok bl cl member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at primes
  rcases primes with rfl|rfl|rfl
  · exact PollockBox.scaled_iff Nat.prime_two (by decide) unit cap h₂
  · exact PollockBox.scaled_iff (by decide : Nat.Prime 3) (by decide) unit cap h₃
  · exact PollockBox.scaled_iff (by decide : Nat.Prime 5) (by decide) unit cap h₅
