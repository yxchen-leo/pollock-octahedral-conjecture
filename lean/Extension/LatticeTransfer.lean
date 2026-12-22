import RegularTransfer
import Mathlib.Data.Int.ModEq

set_option autoImplicit false

/-!
An integral embedding of a scaled form transfers every congruence to the
source. A finite cover by rational maps transfers a global representation
back. The maps need not be inverses, and may depend on the residue class.
-/
namespace Octahedral.Transfer

abbrev Triple := ℕ × ℕ × ℕ
abbrev Row := ℤ × ℤ × ℤ
abbrev Mat := Row × Row × Row

def Regular (f : Triple) := DiagonalRegular f.1 f.2.1 f.2.2

def val (f : Triple) (x y z : ℕ) := f.1*x^2 + f.2.1*y^2 + f.2.2*z^2

def dot (f : Triple) (u v : Row) : ℤ :=
  f.1 * u.1 * v.1 + f.2.1 * u.2.1 * v.2.1 + f.2.2 * u.2.2 * v.2.2

def lin (r : Row) (x y z : ℕ) : ℤ := r.1*x + r.2.1*y + r.2.2*z

def transpose (M : Mat) : Mat :=
  ((M.1.1, M.2.1.1, M.2.2.1),
   (M.1.2.1, M.2.1.2.1, M.2.2.2.1),
   (M.1.2.2, M.2.1.2.2, M.2.2.2.2))

/-- Six coefficient tests for the identity a Q_f(Mx) = b Q_g(x). -/
def isMap (f g : Triple) (a b : ℕ) (M : Mat) : Bool :=
  let (u,v,w) := transpose M
  (a : ℤ) * dot f u u == (b : ℤ) * g.1 &&
  (a : ℤ) * dot f v v == (b : ℤ) * g.2.1 &&
  (a : ℤ) * dot f w w == (b : ℤ) * g.2.2 &&
  dot f u v == 0 && dot f u w == 0 && dot f v w == 0

theorem isMap_sound {f g : Triple} {a b : ℕ} {M : Mat} (ok : isMap f g a b M)
    (x y z : ℕ) :
    a * val f (lin M.1 x y z).natAbs (lin M.2.1 x y z).natAbs
      (lin M.2.2 x y z).natAbs = b * val g x y z := by
  simp only [isMap, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨hu,hv⟩,hw⟩,huv⟩,huw⟩,hvw⟩ := ok
  apply Int.ofNat_inj.mp
  simp only [val, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq]
  let u := (transpose M).1
  let v := (transpose M).2.1
  let w := (transpose M).2.2
  calc
    _ = (a : ℤ) * dot f u u * x^2 + a * dot f v v * y^2 + a * dot f w w * z^2 +
        2*a*(dot f u v*x*y + dot f u w*x*z + dot f v w*y*z) := by
          simp only [dot, u, v, w, transpose, lin]
          ring
    _ = _ := by
      dsimp only [u,v,w]
      rw [hu,hv,hw,huv,huw,hvw]
      ring

def integral (d : ℕ) (M : Mat) (x y z : ℕ) : Bool :=
  lin M.1 x y z % d == 0 && lin M.2.1 x y z % d == 0 && lin M.2.2 x y z % d == 0

theorem unscale {f g : Triple} {k d x y z : ℕ} {M : Mat} (hd : 0 < d)
    (eq : isMap f g k (d^2) M) (h : integral d M x y z) :
    ∃ r s t : ℕ, k * val f r s t = val g x y z := by
  simp only [integral, Bool.and_eq_true, beq_iff_eq, ← Int.dvd_iff_emod_eq_zero] at h
  have aux {a : ℤ} (ha : (d : ℤ) ∣ a) : d ∣ a.natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr ha
  obtain ⟨r,hr⟩ := aux h.1.1
  obtain ⟨s,hs⟩ := aux h.1.2
  obtain ⟨t,ht⟩ := aux h.2
  have e := isMap_sound eq x y z
  rw [hr,hs,ht] at e
  refine ⟨r,s,t,Nat.eq_of_mul_eq_mul_left (show 0 < d^2 by positivity) ?_⟩
  rw [← e]
  unfold val
  ring

theorem integral_lift {d x y z x' y' z' : ℕ} {M : Mat}
    (hx : x ≡ x' [MOD d]) (hy : y ≡ y' [MOD d]) (hz : z ≡ z' [MOD d])
    (h : integral d M x y z) : integral d M x' y' z' := by
  have l (r : Row) : lin r x y z ≡ lin r x' y' z' [ZMOD (d : ℤ)] :=
    (((Int.natCast_modEq_iff.mpr hx).mul_left _).add
      ((Int.natCast_modEq_iff.mpr hy).mul_left _)).add
      ((Int.natCast_modEq_iff.mpr hz).mul_left _)
  unfold integral at *
  unfold Int.ModEq at l
  rw [← l M.1, ← l M.2.1, ← l M.2.2]
  exact h

/-- A period for squares and the divisibility tests. In particular one may
use half the modulus for some powers of two. -/
structure Step where
  k : ℕ
  d : ℕ
  m : ℕ
  period : ℕ
  mask : ℕ
  embed : Mat
  maps : List Mat

def grid (n : ℕ) (test : ℕ → ℕ → ℕ → Bool) : Bool :=
  (List.range n).all fun x => (List.range n).all fun y =>
    (List.range n).all fun z => test x y z

theorem grid_at {n : ℕ} {test : ℕ → ℕ → ℕ → Bool} (h : grid n test) (hn : 0 < n)
    (x y z : ℕ) : test (x%n) (y%n) (z%n) := by
  simp only [grid, List.all_eq_true, List.mem_range] at h
  exact h _ (Nat.mod_lt x hn) _ (Nat.mod_lt y hn) _ (Nat.mod_lt z hn)

def valid (f g : Triple) (s : Step) : Bool :=
  decide (0 < s.k ∧ 0 < s.d ∧ 0 < s.m ∧ 0 < s.period ∧
    s.d ∣ s.period ∧ s.m ∣ s.period^2 ∧ s.m ∣ 2*s.period) &&
  isMap g f 1 s.k s.embed &&
  s.maps.all (isMap f g s.k (s.d^2)) &&
  grid s.period (fun x y z => s.mask.testBit (s.k * val f x y z % s.m)) &&
  grid s.period (fun x y z => !(s.mask.testBit (val g x y z % s.m)) ||
    s.maps.any (fun M => integral s.d M x y z))

theorem sqPeriod (x : ℕ) {m p : ℕ} (h : m ∣ p^2) (h' : m ∣ 2*p) :
    (x%p)^2 ≡ x^2 [MOD m] := by
  have key (r q : ℕ) : r^2 ≡ (r+p*q)^2 [MOD m] := by
    rw [show (r+p*q)^2 = r^2 + (p^2*q^2+2*p*(r*q)) by ring]
    simpa only [add_zero] using
        ((Nat.modEq_zero_iff_dvd.mpr
          (dvd_add (dvd_mul_of_dvd_left h (q^2)) (dvd_mul_of_dvd_left h' (r*q)))).add_left
          (r^2)).symm
  simpa only [Nat.mod_add_div] using key (x%p) (x/p)

theorem valPeriod (f : Triple) (x y z : ℕ) {m p : ℕ}
    (h : m ∣ p^2) (h' : m ∣ 2*p) :
    val f (x%p) (y%p) (z%p) ≡ val f x y z [MOD m] :=
  (((sqPeriod x h h').mul_left _).add ((sqPeriod y h h').mul_left _)).add
    ((sqPeriod z h h').mul_left _)

/-- This is the full local-to-global implication, for an arbitrary target.
The machine search that proposes the matrices is outside the proof. -/
theorem transfer {f g : Triple} (s : Step) (ok : valid f g s) (reg : Regular g) :
    Regular f := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hk,hd,hm,hp,hdp,hm2,hm'⟩,embed⟩,maps⟩,mask⟩,cover⟩ := ok
  intro n loc
  have lifted (m : ℕ) (pos : 0 < m) : HasMod g.1 g.2.1 g.2.2 (s.k*n) m := by
    obtain ⟨x,y,z,h⟩ := loc m pos
    have he := isMap_sound embed x y z
    rw [one_mul] at he
    refine ⟨(lin s.embed.1 x y z).natAbs, (lin s.embed.2.1 x y z).natAbs,
      (lin s.embed.2.2 x y z).natAbs, ?_⟩
    exact (show _ ≡ _ [MOD m] from congrArg (· % m) he).trans (h.mul_left s.k)
  obtain ⟨x,y,z,hxyz⟩ := reg (s.k*n) lifted
  change s.k*n = val g x y z at hxyz
  obtain ⟨u,v,w,hu⟩ := loc _ hm
  have mm := grid_at mask hp u v w
  have rr := grid_at cover hp x y z
  have eq := ((valPeriod f u v w hm2 hm').trans hu).mul_left s.k
  rw [hxyz] at eq
  have key := eq.trans (valPeriod g x y z hm2 hm').symm
  unfold Nat.ModEq at key
  change s.mask.testBit _ = true at mm
  rw [key] at mm
  simp only [mm, Bool.not_true, Bool.false_or, List.any_eq_true] at rr
  obtain ⟨M,hM,hint⟩ := rr
  have hp' (t : ℕ) := (Nat.mod_modEq t s.period).of_dvd hdp
  have H := integral_lift (hp' x) (hp' y) (hp' z) hint
  obtain ⟨a,b,c,h⟩ := unscale hd (List.all_eq_true.mp maps M hM) H
  exact ⟨a,b,c,Nat.eq_of_mul_eq_mul_left hk (hxyz.trans h.symm)⟩

end Octahedral.Transfer
