import BinaryDescent

/-!
Elementary reduction of positive definite ternary Gram matrices.
The off-diagonal entries f, g, h correspond to yz, zx, xy respectively.
We keep witnesses for the entire bilinear form, including mixed products.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Mordell

@[ext] structure Point where
  x : ℤ
  y : ℤ
  z : ℤ

@[ext] structure Gram where
  a : ℤ
  b : ℤ
  c : ℤ
  f : ℤ
  g : ℤ
  h : ℤ

def zero : Point := ⟨0,0,0⟩
def e₁ : Point := ⟨1,0,0⟩
def e₂ : Point := ⟨0,1,0⟩
def e₃ : Point := ⟨0,0,1⟩

def bi (P : Gram) (u v : Point) :=
  P.a*u.x*v.x + P.b*u.y*v.y + P.c*u.z*v.z +
  P.f*(u.y*v.z+u.z*v.y) + P.g*(u.z*v.x+u.x*v.z) + P.h*(u.x*v.y+u.y*v.x)
def value (P : Gram) (u : Point) := bi P u u
def det (P : Gram) :=
  P.a*P.b*P.c+2*P.f*P.g*P.h-P.a*P.f^2-P.b*P.g^2-P.c*P.h^2
def trace (P : Gram) := P.a+P.b+P.c
def Pos (P : Gram) := ∀ u, u ≠ zero → 0 < value P u

theorem diag_pos {P : Gram} (h : Pos P) : 0 < P.a ∧ 0 < P.b ∧ 0 < P.c := by
  exact ⟨by simpa [value,bi,e₁] using h e₁ (by simp [e₁,zero]),
         by simpa [value,bi,e₂] using h e₂ (by simp [e₂,zero]),
         by simpa [value,bi,e₃] using h e₃ (by simp [e₃,zero])⟩

structure Goes (P Q : Gram) : Prop where
  disc : det Q = det P
  pos : Pos P → Pos Q
  transport : ∃ T : Point → Point, ∀ x y, bi Q (T x) (T y) = bi P x y

theorem Goes.refl (P : Gram) : Goes P P := ⟨rfl,id,id,fun _ _ => rfl⟩

theorem Goes.trans {P Q R : Gram} (a : Goes P Q) (b : Goes Q R) : Goes P R := by
  obtain ⟨u,hu⟩ := a.transport
  obtain ⟨v,hv⟩ := b.transport
  exact ⟨b.disc.trans a.disc,b.pos ∘ a.pos,v ∘ u,fun x y => (hv _ _).trans (hu x y)⟩

theorem change {P Q : Gram} (T S : Point → Point) (ht : T zero = zero)
    (hs : ∀ u, T (S u) = u) (he : det Q = det P)
    (hb : ∀ u v, bi Q (T u) (T v) = bi P u v) : Goes P Q := by
  refine ⟨he,?_,T,hb⟩
  intro hp u hu
  have h0 : S u ≠ zero := fun h => hu ((hs u).symm.trans ((congrArg T h).trans ht))
  have e := hb (S u) (S u)
  rw [hs] at e
  unfold value
  rw [e]
  exact hp _ h0

def cycle (P : Gram) : Gram := ⟨P.b,P.c,P.a,P.g,P.h,P.f⟩
def swap (P : Gram) : Gram := ⟨P.b,P.a,P.c,P.g,P.f,P.h⟩
def signs (P : Gram) (i j : ℤ) : Gram :=
  ⟨P.a,P.b,P.c,j*P.f,i*P.g,i*j*P.h⟩
def shift (P : Gram) (r s t : ℤ) : Gram :=
  ⟨P.a,P.b+2*r*P.h+r^2*P.a,
   P.c+2*s*P.g+2*t*P.f+s^2*P.a+t^2*P.b+2*s*t*P.h,
   P.f+r*P.g+s*P.h+t*P.b+r*s*P.a+r*t*P.h,
   P.g+s*P.a+t*P.h,P.h+r*P.a⟩

theorem goes_cycle (P : Gram) : Goes P (cycle P) := by
  apply change (fun v => ⟨v.y,v.z,v.x⟩) (fun v => ⟨v.z,v.x,v.y⟩) rfl (fun _ => rfl)
  · simp only [cycle,det]; ring
  · intro u v; simp only [cycle,bi]; ring

theorem goes_swap (P : Gram) : Goes P (swap P) := by
  apply change (fun v => ⟨v.y,v.x,v.z⟩) (fun v => ⟨v.y,v.x,v.z⟩) rfl (fun _ => rfl)
  · simp only [swap,det]; ring
  · intro u v; simp only [swap,bi]; ring

theorem goes_signs (P : Gram) (i j : ℤ) (hi : i = 1 ∨ i = -1)
    (hj : j = 1 ∨ j = -1) : Goes P (signs P i j) := by
  apply change (fun v => ⟨i*v.x,j*v.y,v.z⟩) (fun v => ⟨i*v.x,j*v.y,v.z⟩)
  · simp [zero]
  · intro u
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> ext <;> simp
  · rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp only [signs,det] <;> ring
  · intro u v
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp only [signs,bi] <;> ring

theorem goes_shift (P : Gram) (r s t : ℤ) : Goes P (shift P r s t) := by
  apply change (fun v => ⟨v.x-r*v.y+(r*t-s)*v.z,v.y-t*v.z,v.z⟩)
    (fun v => ⟨v.x+r*v.y+s*v.z,v.y+t*v.z,v.z⟩)
  · simp [zero]
  · intro v; ext <;> ring
  · simp only [shift,det]; ring
  · intro u v; simp only [shift,bi]; ring

end Octahedral.Mordell
