import HamiltonDivisor

/-!
Integral coordinates for L = 3. The odd norm condition forces one
of the two Eisenstein pairs to vanish modulo 2, so one of the three
left units 1, j, 1−j makes both second coordinates even.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Octahedral.Rotation

def hex (x : V) : V := ⟨x.a-x.c, 2*x.c, x.b+x.d, -2*x.d⟩
def unhex (x : V) : V := ⟨2*x.a+x.b,2*x.c+x.d,x.b,-x.d⟩

theorem hex_norm (x : V) : N 1 (hex x) = norm 3 x := by
  simp only [N,norm,hex]; ring

theorem pair_odd (x y : ℤ) (h : ¬(x%2 = 0 ∧ y%2 = 0)) :
    (x^2 + x*y + y^2)%2 = 1 := by
  have e : 2 * (x^2+x*y+y^2) = x^2+y^2+(x+y)^2 := by ring
  have := Binary.sq4 x
  have := Binary.sq4 y
  have := Binary.sq4 (x+y)
  have h' : x%2 = 0 ∨ x%2 = 1 := by omega
  have h'' : y%2 = 0 ∨ y%2 = 1 := by omega
  rcases h' with h'|h' <;> rcases h'' with h''|h'' <;> omega

theorem choose_unit {p : ℤ} (ho : p%2 = 1) {q : V} (hq : N 1 q = p) :
    ∃ l : V, N 1 l = 1 ∧ (mul 1 l q).b%2 = 0 ∧ (mul 1 l q).d%2 = 0 := by
  have h : (q.a%2 = 0 ∧ q.b%2 = 0) ∨ (q.c%2 = 0 ∧ q.d%2 = 0) := by
    by_contra! h
    have hh := pair_odd q.a q.b (by tauto)
    have hh' := pair_odd q.c q.d (by tauto)
    simp only [N,one_mul] at hq
    omega
  by_cases h1 : q.b%2 = 0 ∧ q.d%2 = 0
  · exact ⟨⟨1,0,0,0⟩,by decide, by simpa [mul] using h1⟩
  by_cases h2 : q.a%2 = 0 ∧ q.c%2 = 0
  · exact ⟨⟨1,-1,0,0⟩,by decide, by simp [mul]; constructor <;> omega⟩
  · exact ⟨⟨0,1,0,0⟩,by decide, by simp [mul]; constructor <;> omega⟩

theorem divisor_three {p : ℕ} (hp : p.Prime) (ho : (p:ℤ)%2 = 1) (X : V)
    (pos : 0 < norm 3 X) (small : norm 3 X < (p:ℤ)^2) (dv : (p:ℤ) ∣ norm 3 X) :
    HasDivisor 3 X p := by
  rw [← hex_norm] at pos small dv
  obtain ⟨q,hq,hr⟩ := divisor (Or.inr rfl) hp _ pos small dv
  obtain ⟨l,hl,hb,hd⟩ := choose_unit ho hq
  obtain ⟨u,hu⟩ := right_left hr l
  have he : N 1 (mul 1 l q) = p := by rw [norm_mul,hl,hq,one_mul]
  generalize mul 1 l q = w at *
  obtain ⟨v,hv⟩ : ∃ v, w = hex v := by
    refine ⟨⟨w.a+w.b/2,w.c+w.d/2,w.b/2,-(w.d/2)⟩,?_⟩
    ext <;> simp only [hex] <;> omega
  rw [hv] at hu he
  rw [hex_norm] at he
  refine ⟨v,he,odd_scale ho (y:=unhex u) ?_⟩
  rw [show scale 2 (prod 3 X (conj v)) = unhex (mul 1 (hex X) (star 1 (hex v))) by
    ext <;> simp only [hex,unhex,prod,scale,mul,star,conj] <;> ring, hu]
  ext <;> simp only [unhex,scale] <;> ring

end Octahedral.Rotation
