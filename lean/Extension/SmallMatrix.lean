import GramClassify
import SmallScale

/-!
Mordell's construction with a variable common divisor. Write
n = s r t and D = s l. Choose a prime p and integers a,b,c satisfying
a r t = p + s and c p = l + r t b². The resulting ternary matrix
has determinant D, first diagonal entry n and leading minor s p.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Mordell

open Transfer Binary

def matrix (s r t a b c : ℤ) : Gram := ⟨s*r*t,a,c,b,0,s⟩

section Construction

variable {s r t l p a b c : ℤ}

theorem matrix_det (ha : a*r*t = p+s) (hc : c*p = l+r*t*b^2) :
    det (matrix s r t a b c) = s*l := by
  simp only [matrix,det]
  linear_combination s*c*ha + s*hc

theorem matrix_pos (hs : 0 < s) (hr : 0 < r) (ht : 0 < t) (hl : 0 < l)
    (hp : 0 < p) (ha : a*r*t = p+s) (hc : c*p = l+r*t*b^2) :
    Pos (matrix s r t a b c) := by
  intro u hu
  have e : r*t*p * value (matrix s r t a b c) u =
      s*p*(r*t*u.x+u.y)^2 + (p*u.y+r*t*b*u.z)^2 + r*t*l*u.z^2 := by
    simp only [matrix,value,bi]
    linear_combination p*u.y^2*ha + r*t*u.z^2*hc
  have hn : 0 ≤ s*p*(r*t*u.x+u.y)^2 := by positivity
  have hm : 0 ≤ (p*u.y+r*t*b*u.z)^2 := sq_nonneg _
  have hk : 0 ≤ r*t*l*u.z^2 := by positivity
  by_contra! h
  have h0 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r*t*p by positivity) h
  rw [e] at h0
  have hz : u.z = 0 := by
    have h' : r*t*l*u.z^2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h').resolve_left (by positivity))
  have hy : u.y = 0 := by
    have h' : (p*u.y+r*t*b*u.z)^2 = 0 := by linarith
    simpa [hz,hp.ne'] using sq_eq_zero_iff.mp h'
  have hx : u.x = 0 := by
    have h' : s*p*(r*t*u.x+u.y)^2 = 0 := by linarith
    have := sq_eq_zero_iff.mp ((mul_eq_zero.mp h').resolve_left (by positivity))
    simpa [hy,hr.ne',ht.ne'] using this
  exact hu (Point.ext hx hy hz)

theorem first_minor (ha : a*r*t = p+s) (b c : ℤ) :
    minor (matrix s r t a b c) e₁ e₂ = s*p := by
  simp only [minor,matrix,e₁,e₂,bi,value]
  linear_combination s*ha

theorem last_minor (ha : a*r*t = p+s) (hc : c*p = l+r*t*b^2) :
    r*t*minor (matrix s r t a b c) e₂ e₃ = l+s*c := by
  simp only [minor,matrix,e₂,e₃,bi,value]
  linear_combination c*ha + hc

end Construction

theorem to_base {D n : ℕ} (hd : Domain D) {P : Gram} (hp : Pos P)
    (he : det P = D) (hm : Mark D P) (h : value P e₁ = n) : Represented (base D) n := by
  have d : Disc D := by unfold Domain at hd; unfold Disc; omega
  obtain ⟨v,hv⟩ := represent d hp he hm e₁
  rw [h] at hv
  rcases hd with rfl|rfl|rfl
  · apply signed (a:=1) (b:=1) (c:=3) v.x v.y v.z
    rw [hv]
    norm_num [value,model,bi]
    ring
  · apply signed (a:=1) (b:=2) (c:=5) v.x v.y v.z
    rw [hv]
    norm_num [value,model,bi]
    ring
  · apply signed (a:=1) (b:=3) (c:=10) v.x v.y v.z
    rw [hv]
    norm_num [value,model,bi]
    ring

end Octahedral.Mordell
