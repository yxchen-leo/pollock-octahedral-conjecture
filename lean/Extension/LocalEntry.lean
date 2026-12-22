import LocalMasks
import CoverBands

/-!
A local certificate keeps one substitution throughout the three tests.
The masks can deliberately omit residues. The five-adic mask uses just
the five positions for precision one, starting at bit zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer

def scaled (h : ℕ) (g : Triple) : Triple := (h*g.1,h*g.2.1,h*g.2.2)

def Lifts (h : ℕ) (g : Triple) (d m r : ℕ) : Prop :=
  ∀ t : ℕ, t<d → t%m=r%m →
    ∃ U V W : ℕ, U<d ∧ V<d ∧ W<d ∧
      (h*(g.1*U^2+g.2.1*V^2+g.2.2*W^2))%d=t

theorem mask_lifts {h p k s n j r u b : ℕ} {g : Triple}
    (hp : 0 < p) (hj : j ≤ k) (hu : r ≡ u [MOD p^j])
    (hb : b &&& profile (scaled h g) p k s n = b)
    (he : b.testBit (start p j + u%p^j)) :
    Lifts h g (p^(k+s)) (p^k) r := by
  let f := scaled h g
  have has : Profiles.AllLifts f.1 f.2.1 f.2.2 (p^(k+s)) (p^k) r := by
    intro t ht
    apply profile_sound (f:=f) (n:=n) hp hj
    have e := congrArg (fun x : ℕ => x.testBit (start p j+u%p^j)) hb
    rw [Nat.testBit_and,he,Bool.true_and] at e
    rw [show t%p^j = u%p^j from (ht.of_dvd (Nat.pow_dvd_pow p hj)).trans hu]
    exact e
  intro t ht et
  obtain ⟨x,y,z,hx,hy,hz,e⟩ := (Profiles.allLifts_iff (by positivity)
    (Nat.pow_dvd_pow p (Nat.le_add_right k s))).mp has t ht et
  refine ⟨x,y,z,hx,hy,hz,?_⟩
  convert e using 2
  unfold f scaled
  dsimp
  ring

structure Entry where
  f : Triple
  two : ℕ
  three : ℕ
  five : ℕ

structure Substitution where
  h : ℕ
  g : Triple
  roots : Triple

def Matches (e : Entry) (s : Substitution) : Prop :=
  s.g ∈ listed ∧ s.h ∣ 62208 ∧
  e.f.1*s.roots.1^2=s.h*s.g.1 ∧
  e.f.2.1*s.roots.2.1^2=s.h*s.g.2.1 ∧
  e.f.2.2*s.roots.2.2^2=s.h*s.g.2.2

def valid (e : Entry) (s : Substitution) : Bool :=
  let f := scaled s.h s.g
  decide (s.g ∈ listed) && decide (s.h ∣ 62208) &&
  (e.f.1*s.roots.1^2 == s.h*s.g.1) &&
  (e.f.2.1*s.roots.2.1^2 == s.h*s.g.2.1) &&
  (e.f.2.2*s.roots.2.2^2 == s.h*s.g.2.2) &&
  (e.two &&& profile f 2 8 4 64 == e.two) &&
  (e.three &&& profile f 3 5 2 64 == e.three) &&
  ((2*e.five) &&& profile f 5 1 2 24 == 2*e.five)

def Accepts (e : Entry) (i j u v w : ℕ) : Prop :=
  e.two.testBit (start 2 i + u%2^i) ∧ e.three.testBit (start 3 j + v%3^j) ∧
  e.five.testBit (w%5) = true

def Local (e : Entry) (r : ℕ) : Prop :=
  ∃ s : Substitution, Matches e s ∧
    Lifts s.h s.g 4096 256 r ∧ Lifts s.h s.g 2187 243 r ∧ Lifts s.h s.g 125 5 r

def Certified (e : Entry) : Prop :=
  ∀ i j u v w r : ℕ, i ≤ 8 → j ≤ 5 → Accepts e i j u v w →
    r ≡ u [MOD 2^i] → r ≡ v [MOD 3^j] → r ≡ w [MOD 5] → Local e r

theorem valid_sound {e : Entry} {s : Substitution} (hs : valid e s) : Certified e := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,b2⟩,b3⟩,b5⟩ := hs
  intro i j u v w r hi hj h hu hv hw
  refine ⟨s,⟨h0,h1,h2,h3,h4⟩,mask_lifts (by decide) hi hu b2 h.1,
    mask_lifts (by decide) hj hv b3 h.2.1,?_⟩
  apply mask_lifts (p:=5) (j:=1) (by decide) le_rfl hw b5
  rw [show 2*e.five = e.five <<< 1 by rw [Nat.shiftLeft_eq,mul_comm],
    start,start,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  simpa using h.2.2

end Octahedral.Grid
