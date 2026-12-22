import LocalProfiles
import LatticeTransfer

/-!
Small bit sets for the local images of a scaled ternary form. A set
bit always certifies an actual congruence. We only need a sufficient
test, so the coordinates enumerated in a shift can be truncated.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer

def shifts (m a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => shifts m a b k ||| (b <<< (a*k^2%m))

theorem shifts_sound {m a b n k : ℕ} (h : (shifts m a b k).testBit n = true) :
    ∃ x t : ℕ, b.testBit t = true ∧ t + a*x^2 ≡ n [MOD m] := by
  induction k with
  | zero => simp [shifts] at h
  | succ k ih =>
    rw [shifts,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨k,n-(a*k^2%m),h.2,?_⟩
    exact (((Nat.mod_modEq _ m).symm.add_left (n-(a*k^2%m))).trans
      (by rw [Nat.sub_add_cancel h.1]))

def raw (f : Triple) (m k : ℕ) :=
  shifts m f.2.2 (shifts m f.2.1 (shifts m f.1 1 k) k) k

theorem raw_sound {f : Triple} {m k n : ℕ} (h : (raw f m k).testBit n) :
    HasMod f.1 f.2.1 f.2.2 n m := by
  obtain ⟨z,r,hz,e⟩ := shifts_sound h
  obtain ⟨y,s,hy,ey⟩ := shifts_sound hz
  obtain ⟨x,t,hx,ex⟩ := shifts_sound hy
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hx
  rw [hx,zero_add] at ex
  exact ⟨x,y,z,(((ex.add_right _).trans ey).add_right _).trans e⟩

def fold3 (m b : ℕ) := (b ||| (b >>> m) ||| (b >>> (2*m))) % 2^m

def Sound (f : Triple) (m period block : ℕ) :=
  ∀ t : ℕ, block.testBit (t%period) = true → HasMod f.1 f.2.1 f.2.2 t m

theorem fold3_sound (f : Triple) (m k : ℕ) :
    Sound f m m (fold3 m (raw f m k)) := by
  intro t h
  simp only [fold3,Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftRight,
             Bool.and_eq_true,Bool.or_eq_true] at h
  have tr (n : ℕ) (h : (raw f m k).testBit n) (e : n ≡ t [MOD m]) :
      HasMod f.1 f.2.1 f.2.2 t m := by
    obtain ⟨x,y,z,hx⟩ := raw_sound h
    exact ⟨x,y,z,hx.trans e⟩
  rcases h.2 with (h|h)|h
  · exact tr _ h (Nat.mod_modEq _ _)
  · exact tr _ h (by simp [Nat.ModEq])
  · exact tr _ h (by rw [mul_comm 2]; simp [Nat.ModEq,Nat.add_mod])

/-- Intersect p consecutive copies of a block of m bits. -/
def collapse (m b : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => if p = 0 then b else
      let w := collapse m b p
      w &&& (w >>> m)

theorem collapse_sound {m b i p : ℕ} (h : (collapse m b p).testBit i) (u : ℕ)
    (hu : u < p) : b.testBit (i+m*u) = true := by
  induction p generalizing i u with
  | zero => omega
  | succ p ih =>
    rw [collapse] at h
    split at h
    · rw [show u = 0 by omega,mul_zero,add_zero]
      exact h
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at h
    cases u with
    | zero => exact ih h.1 _ (by omega)
    | succ v =>
      rw [show i+m*(v+1) = m+i+m*v by ring]
      exact ih h.2 _ (by omega)

theorem lower {f : Triple} {d m p b : ℕ} (hm : 0 < m) (hp : 0 < p)
    (h : Sound f d (m*p) b) : Sound f d m (collapse m b p) := by
  intro t ht
  let r := t%(m*p)
  have e : t%m = r%m := (Nat.mod_mul_right_mod _ _ _).symm
  rw [e] at ht
  have l : r/m < p := (Nat.div_lt_iff_lt_mul hm).mpr
    (by rw [mul_comm p]; exact Nat.mod_lt _ (by positivity))
  have hb := collapse_sound ht (r/m) l
  rw [Nat.mod_add_div] at hb
  exact h t hb

def lowerBy (p t : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | j+1, b => lowerBy p t j (collapse (p^(t+j)) b p)

theorem lowerBy_sound {f : Triple} {d p t j b : ℕ} (hp : 0 < p)
    (h : Sound f d (p^(t+j)) b) : Sound f d (p^t) (lowerBy p t j b) := by
  induction j generalizing b with
  | zero => exact h
  | succ j ih =>
    rw [lowerBy]
    rw [← Nat.add_assoc,pow_succ] at h
    exact ih (lower (by positivity) hp h)

def start (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => start p j + p^j

def pack (p : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b%2
  | j+1, b => (b <<< start p (j+1)) |||
      ((pack p j (collapse (p^j) b p)) % 2^(start p (j+1)))

theorem start_bound {j k : ℕ} (p : ℕ) (h : j ≤ k) : start p j + p^j ≤ start p (k+1) := by
  induction k, h using Nat.le_induction with
  | base => rw [start]
  | succ k _ ih => exact ih.trans (Nat.le_add_right _ _)

theorem pack_sound {f : Triple} {d p j k b : ℕ} (hp : 0 < p) (hj : j ≤ k)
    (h : Sound f d (p^k) b) (t : ℕ)
    (he : (pack p k b).testBit (start p j + t%p^j)) :
    HasMod f.1 f.2.1 f.2.2 t d := by
  induction k generalizing b with
  | zero =>
    obtain rfl : j = 0 := by omega
    have e : b%2 = b%2^1 := rfl
    rw [pack,e,Nat.testBit_mod_two_pow,Bool.and_eq_true,start,zero_add] at he
    exact h t he.2
  | succ k ih =>
    rw [pack,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Nat.testBit_mod_two_pow,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      decide_eq_true_eq] at he
    rcases he with he|he
    · have ej : j = k+1 := by
        by_contra! h'
        have := start_bound p (show j ≤ k by omega)
        have := Nat.mod_lt t (pow_pos hp j)
        omega
      subst j
      rw [Nat.add_sub_cancel_left] at he
      exact h t he.2
    · have ej : j ≤ k := by
        by_contra! h'
        have : j = k+1 := by omega
        rw [this] at he
        exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) he.1
      rw [pow_succ] at h
      exact ih ej (lower (by positivity) hp h) he.2

def profile (f : Triple) (p k s n : ℕ) :=
  let d := p^(k+s)
  pack p k (lowerBy p k s (fold3 d (raw f d n)) % 2^(p^k))

theorem profile_sound {f : Triple} {p k s n j : ℕ} (hp : 0 < p) (hj : j ≤ k)
    (t : ℕ) (he : (profile f p k s n).testBit (start p j + t%p^j)) :
    HasMod f.1 f.2.1 f.2.2 t (p^(k+s)) := by
  apply pack_sound hp hj _ t he
  intro u hu
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at hu
  exact lowerBy_sound (t:=k) (j:=s) hp (fold3_sound f _ n) u hu.2

end Octahedral.Grid
