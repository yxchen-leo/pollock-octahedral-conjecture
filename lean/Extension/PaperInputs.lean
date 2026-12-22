import PaperRegular
import GridJoin

/-!
A direct statement of the three local tests and of compatibility.
The substitution is chosen once for all primes, with strictly
positive integer multipliers, and permits a permutation of f.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Octahedral.Paper

open Grid Transfer

def Tests (g : Triple) (h M : ℕ) : Prop :=
  Lifts h g 4096 256 M ∧ Lifts h g 2187 243 M ∧ Lifts h g 125 5 M

theorem regular_tests {g : Triple} {h M : ℕ} (mem : g ∈ listed) (hd : h ∣ 62208)
    (t : Tests g h M) :
    ∃ X Y Z : ℤ, (M:ℤ) = h*(g.1*X^2+g.2.1*Y^2+g.2.2*Z^2) := by
  obtain ⟨x,y,z,he⟩ := Mordell.h2 _ _ _ h M mem hd t.1 t.2.1 t.2.2
  exact ⟨x,y,z,by exact_mod_cast he⟩

def Compatible (f : Fin 3 → ℕ) (h : ℕ) (g : Triple) : Prop :=
  g ∈ listed ∧ h ∣ 62208 ∧
    ∃ (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → ℕ),
      ∀ i, 0<b i ∧ f (σ i)*(b i)^2 = h * coords g i

theorem admissible_iff {f : Fin 3 → ℕ} {r : ℕ} :
    Admissible f r ↔ ∃ (h : ℕ) (g : Triple), Compatible f h g ∧ Tests g h r := by
  constructor
  · rintro ⟨e,σ,em,s,hs,t⟩
    obtain ⟨_,u,v,w⟩ := positive_substitution hs
    obtain ⟨mem,hd,x,y,z⟩ := hs
    refine ⟨s.h,s.g,⟨mem,hd,σ,coords s.roots,?_⟩,t⟩
    intro i
    rw [em]
    fin_cases i
    · exact ⟨u,x⟩
    · exact ⟨v,y⟩
    · exact ⟨w,z⟩
  · rintro ⟨h,g,⟨mem,hd,σ,b,p⟩,t⟩
    refine ⟨⟨(f (σ 0),f (σ 1),f (σ 2)),0,0,0⟩,σ,?_,
      ⟨h,g,(b 0,b 1,b 2)⟩,⟨mem,hd,(p 0).2,(p 1).2,(p 2).2⟩,t⟩
    intro i
    fin_cases i <;> rfl

theorem square_invariance {h d m M u : ℕ} {g : Triple}
    (hd : 0<d) (hm : m ∣ d) (cp : u.Coprime d) :
    Lifts h g d m (M*u^2) ↔ Lifts h g d m M := by
  rw [scaled_iff hd hm,scaled_iff hd hm]
  exact Profiles.square_unit hm cp

end Octahedral.Paper
