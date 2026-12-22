import QuaternionDivisor
import BinaryDescent

/-!
From the two orders to the integral coordinates (a,b,c,d) in which
i² = −1, j² = −L, k = ij. For L = 2 a parity choice in the ordinary
Hamilton order is required. For L = 3 we will choose a left unit in
the Eisenstein order. Both losses of a factor of two are cancelled
by the oddness of p.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Octahedral.Rotation

def norm (L : ℤ) (q : V) := q.a^2 + q.b^2 + L*(q.c^2+q.d^2)
def conj (q : V) : V := ⟨q.a,-q.b,-q.c,-q.d⟩

def prod (L : ℤ) (q v : V) : V :=
  ⟨q.a*v.a-q.b*v.b-L*(q.c*v.c+q.d*v.d),
   q.a*v.b+q.b*v.a+L*(q.c*v.d-q.d*v.c),
   q.a*v.c+q.c*v.a+q.d*v.b-q.b*v.d,
   q.a*v.d+q.d*v.a+q.b*v.c-q.c*v.b⟩

def Fits (L : ℤ) (X : V) (p : ℤ) (q : V) :=
  ∃ u, prod L X (conj q) = scale p u

def HasDivisor (L : ℤ) (X : V) (p : ℤ) :=
  ∃ q : V, norm L q = p ∧ Fits L X p q

theorem odd_scale {p : ℤ} (ho : p%2 = 1) {x y : V} (h : scale 2 x = scale p y) :
    ∃ u, x = scale p u := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, p = 1+2*k := ⟨p/2,by omega⟩
  have aux (a b : ℤ) (he : 2*a = p*b) : a = p*(a-k*b) := by
    linear_combination -k*he - a*hk
  exact ⟨sub x (scale k y),V.ext
    (aux _ _ (congrArg V.a h)) (aux _ _ (congrArg V.b h))
    (aux _ _ (congrArg V.c h)) (aux _ _ (congrArg V.d h))⟩

def gauss (x : V) : V := ⟨x.a,x.c,x.b,-x.d⟩

theorem divisor_one {p : ℕ} (hp : p.Prime) (X : V) (pos : 0 < norm 1 X)
    (small : norm 1 X < (p:ℤ)^2) (dv : (p:ℤ) ∣ norm 1 X) : HasDivisor 1 X p := by
  have e (q : V) : N 0 (gauss q) = norm 1 q := by simp only [N,norm,gauss]; ring
  rw [← e] at pos small dv
  obtain ⟨q,hq,u,hu⟩ := divisor (Or.inl rfl) hp _ pos small dv
  refine ⟨gauss q,?_,gauss u,?_⟩
  · rw [← hq]; simp only [norm,N,gauss]; ring
  · rw [show prod 1 X (conj (gauss q)) = gauss (mul 0 (gauss X) (star 0 q)) by
          ext <;> simp only [prod,conj,gauss,mul,star] <;> ring, hu]
    ext <;> simp only [gauss,scale]
    ring

def twice (x : V) : V := ⟨x.a,x.b,x.c-x.d,x.c+x.d⟩
def untwice (x : V) : V := ⟨2*x.a,2*x.b,x.c+x.d,x.d-x.c⟩

theorem twice_norm (x : V) : norm 1 (twice x) = norm 2 x := by
  simp only [norm,twice]; ring

theorem even_last {p : ℤ} (ho : p%2 = 1) {X : V} (h : HasDivisor 1 X p) :
    ∃ q : V, norm 1 (twice q) = p ∧ Fits 1 X p (twice q) := by
  obtain ⟨q,hq,u,hu⟩ := h
  have lift (w : V) (hw : w.c%2 = w.d%2) : ∃ v, w = twice v := by
    exact ⟨⟨w.a,w.b,(w.c+w.d)/2,(w.d-w.c)/2⟩, V.ext rfl rfl
      (by simp only [twice]; omega) (by simp only [twice]; omega)⟩
  by_cases h : q.c%2 = q.d%2
  · obtain ⟨v,hv⟩ := lift q h
    rw [hv] at hq hu
    exact ⟨v,hq,u,hu⟩
  · let w : V := ⟨-q.c,q.d,q.a,-q.b⟩
    have hw : w.c%2 = w.d%2 := by
      simp only [w]
      unfold norm at hq
      have := Binary.sq4 q.a
      have := Binary.sq4 q.b
      have := Binary.sq4 q.c
      have := Binary.sq4 q.d
      omega
    obtain ⟨v,hv⟩ := lift w hw
    refine ⟨v,?_⟩
    rw [← hv]
    constructor
    · rw [← hq]; simp only [w,norm]; ring
    · let F : V → V := fun y => ⟨y.c,y.d,-y.a,-y.b⟩
      refine ⟨F u,?_⟩
      rw [show prod 1 X (conj w) = F (prod 1 X (conj q)) by
        ext <;> simp only [F,w,prod,conj] <;> ring,hu]
      ext <;> simp only [F,scale] <;> ring

theorem divisor_two {p : ℕ} (hp : p.Prime) (ho : (p:ℤ)%2 = 1) (X : V)
    (pos : 0 < norm 2 X) (small : norm 2 X < (p:ℤ)^2) (dv : (p:ℤ) ∣ norm 2 X) :
    HasDivisor 2 X p := by
  rw [← twice_norm] at pos small dv
  obtain ⟨q,hq,u,hu⟩ := even_last ho (divisor_one hp _ pos small dv)
  rw [twice_norm] at hq
  refine ⟨q,hq,odd_scale ho (y := untwice u) ?_⟩
  rw [show scale 2 (prod 2 X (conj q)) = untwice (prod 1 (twice X) (conj (twice q))) by
    ext <;> simp only [scale,prod,conj,untwice,twice] <;> ring,hu]
  ext <;> simp only [untwice,scale] <;> ring

end Octahedral.Rotation
