import EisensteinDivisor
import AuxiliaryPrime

/-!
Integral rotations of L x² + y² + z² for L = 1, 2, 3.
Only existence of a new representation is used, so neither uniqueness
of the right divisor nor primitivity of the starting triple is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Octahedral.Rotation

def form (L x y z : ℤ) := L*x^2+y^2+z^2
def vec (L s x y z : ℤ) : V := ⟨s,L*x,y,z⟩

def A (L : ℤ) (q : V) (x y z : ℤ) :=
  (q.a^2+q.b^2-L*(q.c^2+q.d^2))*x + 2*(q.b*q.c-q.a*q.d)*y + 2*(q.a*q.c+q.b*q.d)*z
def B (L : ℤ) (q : V) (x y z : ℤ) :=
  2*L*(q.a*q.d+q.b*q.c)*x + (q.a^2-q.b^2+L*(q.c^2-q.d^2))*y + 2*(L*q.c*q.d-q.a*q.b)*z
def C (L : ℤ) (q : V) (x y z : ℤ) :=
  2*L*(q.b*q.d-q.a*q.c)*x + 2*(q.a*q.b+L*q.c*q.d)*y + (q.a^2-q.b^2+L*(q.d^2-q.c^2))*z

theorem norm_vec (L s x y z : ℤ) : norm L (vec L s x y z) = s^2+L*form L x y z := by
  simp only [vec,norm,form]; ring

theorem conjugate_vec (L : ℤ) (q : V) (s x y z : ℤ) :
    prod L q (prod L (vec L s x y z) (conj q)) =
      vec L (norm L q*s) (A L q x y z) (B L q x y z) (C L q x y z) := by
  ext <;> simp only [prod,conj,norm,vec,A,B,C] <;> ring

theorem form_rotate (L : ℤ) (q : V) (x y z : ℤ) :
    form L (A L q x y z) (B L q x y z) (C L q x y z) =
      (norm L q)^2*form L x y z := by
  simp only [form,A,B,C,norm]
  ring

def Rotates (L x y z a b c : ℤ) (q : V) : Prop :=
  form L x y z = form L a b c ∧
  A L q x y z = norm L q*a ∧ B L q x y z = norm L q*b ∧ C L q x y z = norm L q*c

theorem rotate_aux {L s x y z : ℤ} {p : ℕ} (hp : p.Prime) (hl : 0 < L)
    (hlt : L < p) (h : HasDivisor L (vec L s x y z) p) :
    ∃ (q : V) (a b c : ℤ), norm L q = p ∧ Rotates L x y z a b c q := by
  obtain ⟨q,hq,u,hu⟩ := h
  have e := conjugate_vec L q s x y z
  rw [hu,show prod L q (scale p u) = scale p (prod L q u) by
    ext <;> simp only [prod,scale] <;> ring] at e
  have hh : (p:ℤ) ∣ L*A L q x y z := ⟨(prod L q u).b,congrArg V.b e.symm⟩
  have hpL : ¬(p:ℤ) ∣ L := fun hd => (not_le.mpr hlt) (Int.le_of_dvd hl hd)
  obtain ⟨a,ha⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hh).resolve_left hpL
  have hb : B L q x y z = (p:ℤ)*(prod L q u).c := congrArg V.c e.symm
  have hc : C L q x y z = (p:ℤ)*(prod L q u).d := congrArg V.d e.symm
  refine ⟨q,a,(prod L q u).c,(prod L q u).d,hq,?_⟩
  unfold Rotates
  rw [hq]
  refine ⟨?_,ha,hb,hc⟩
  have h1 := form_rotate L q x y z
  rw [ha,hb,hc,hq] at h1
  apply mul_left_cancel₀ (show (p:ℤ)^2 ≠ 0 from pow_ne_zero _ (by omega))
  rw [← h1]
  simp only [form]
  ring

theorem rotate8 {n L : ℕ} (hn : n%8 = 1) (hs : ¬IsSquare n) (hl : L = 1 ∨ L = 2)
    {x y z : ℤ} (e : (n:ℤ) = form L x y z) :
    ∃ (q : V) (a b c : ℤ), norm L q%8 = 7 ∧ Rotates L x y z a b c q := by
  obtain ⟨p,s,hp,hp8,h0,h1,h2⟩ := prime8 hn hs hl
  rw [e,← norm_vec] at h0 h1 h2
  have h : HasDivisor L (vec L s x y z) p := by
    rcases hl with rfl|rfl
    · exact divisor_one hp _ h0 h1 h2
    · exact divisor_two hp (by omega) _ h0 h1 h2
  obtain ⟨q,a,b,c,hq,hr⟩ := rotate_aux hp (by omega) (by omega) h
  exact ⟨q,a,b,c,by omega,hr⟩

theorem rotate24 {n : ℕ} (hn : n%24 = 1) (hs : ¬IsSquare n)
    {x y z : ℤ} (e : (n:ℤ) = form 3 x y z) :
    ∃ (q : V) (a b c : ℤ), norm 3 q%24 = 23 ∧ Rotates 3 x y z a b c q := by
  obtain ⟨p,s,hp,hp24,h0,h1,h2⟩ := prime24 hn hs
  rw [e,← norm_vec] at h0 h1 h2
  obtain ⟨q,a,b,c,hq,hr⟩ := rotate_aux hp (by omega) (by omega)
    (L:=3) (s:=s) (x:=x) (y:=y) (z:=z) (divisor_three hp (by omega) _ h0 h1 h2)
  exact ⟨q,a,b,c,by omega,hr⟩

end Octahedral.Rotation
