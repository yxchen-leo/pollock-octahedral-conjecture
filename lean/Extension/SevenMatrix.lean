import SevenGram
import SmallPrime

/-!
For n = s r t and s l = 21 use a leading minor s k p with k = 1
or 2. The extra factor two handles odd n congruent to 7 modulo 8.
The first off-diagonal entry is k s. The matrix equations are
a r t = k (p + k s) and c k p = l + r t b².
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Octahedral.Seven

open Mordell

def form (k s r t a b c : ℤ) : Gram := ⟨s*r*t,a,c,b,0,k*s⟩

section Equations
variable {k s r t l p a b c : ℤ}

theorem form_det (ha : a*r*t = k*(p+k*s)) (hc : c*(k*p) = l+r*t*b^2) :
    det (form k s r t a b c) = s*l := by
  simp only [form,det]
  linear_combination s*c*ha + s*hc

theorem form_pos (hs : 0<s) (hr : 0<r) (ht : 0<t) (hl : 0<l)
    (hk : 0<k) (hp : 0<p) (ha : a*r*t = k*(p+k*s)) (hc : c*(k*p) = l+r*t*b^2) :
    Pos (form k s r t a b c) := by
  intro u hu
  have e : r*t*(k*p) * value (form k s r t a b c) u =
      s*(k*p)*(r*t*u.x+k*u.y)^2 + (k*p*u.y+r*t*b*u.z)^2 + r*t*l*u.z^2 := by
    simp only [form,value,bi]
    linear_combination (k*p)*u.y^2*ha + r*t*u.z^2*hc
  have hn : 0 ≤ s*(k*p)*(r*t*u.x+k*u.y)^2 := by positivity
  have hm : 0 ≤ (k*p*u.y+r*t*b*u.z)^2 := sq_nonneg _
  have hj : 0 ≤ r*t*l*u.z^2 := by positivity
  by_contra! h
  have h0 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r*t*(k*p) by positivity) h
  rw [e] at h0
  have hz : u.z = 0 := by
    have h' : r*t*l*u.z^2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h').resolve_left (by positivity))
  have hy : u.y = 0 := by
    have h' : (k*p*u.y+r*t*b*u.z)^2 = 0 := by linarith
    simpa [hz,hp.ne',hk.ne'] using sq_eq_zero_iff.mp h'
  have hx : u.x = 0 := by
    have h' : s*(k*p)*(r*t*u.x+k*u.y)^2 = 0 := by linarith
    have := sq_eq_zero_iff.mp ((mul_eq_zero.mp h').resolve_left (by positivity))
    simpa [hy,hr.ne',ht.ne'] using this
  exact hu (Point.ext hx hy hz)

theorem first (ha : a*r*t = k*(p+k*s)) (b c : ℤ) :
    minor (form k s r t a b c) e₁ e₂ = k*s*p := by
  simp only [minor,form,e₁,e₂,bi,value]
  linear_combination s*ha

theorem last (ha : a*r*t = k*(p+k*s)) (hc : c*(k*p) = l+r*t*b^2) :
    r*t*minor (form k s r t a b c) e₂ e₃ = l+k*s*(k*c) := by
  simp only [minor,form,e₂,e₃,bi,value]
  linear_combination c*ha + hc

/-- If the divisor of the last equation has an extra 2, change b by p
when necessary. The two quotients have opposite parity. -/
theorem adjust (hk : k=1 ∨ k=2 ∧ r=1) (ht : t%2=1) (hp : p%2=1)
    (hc : c*p=l+r*t*b^2) :
    ∃ b' c' : ℤ, c'*(k*p)=l+r*t*b'^2 := by
  rcases hk with rfl|⟨rfl,rfl⟩
  · exact ⟨b,c,by rw [one_mul]; exact hc⟩
  by_cases g : 2 ∣ c
  · obtain ⟨d,rfl⟩ := g
    exact ⟨b,d,by rw [← hc]; ring⟩
  have f : (t*(2*b+p))%2 = 1 := by
    rw [Int.mul_emod,ht,show (2*b+p)%2=1 by omega]
    decide
  obtain ⟨d,hd⟩ : (2:ℤ) ∣ c+t*(2*b+p) := by
    rw [Int.dvd_iff_emod_eq_zero] at g ⊢
    omega
  refine ⟨b+p,d,?_⟩
  linear_combination hc - p*hd

end Equations
end Octahedral.Seven
