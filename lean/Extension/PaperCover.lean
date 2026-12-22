import PaperRegular
import GridSound
import DirectTraversal

/-!
The exact vector statement in Section 4. The order of the three
coefficients is immaterial, and the minimum is required to be attained.
The equivalence below accounts for the permutation in admissibility.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Octahedral.Paper

open Grid Transfer

def Witness (y z s x e : ℕ) : Prop :=
  ∃ (w J c a r : ℕ) (f : Fin 3 → ℕ),
    0<w ∧ w ∣ 53496602689536 ∧
    (∀ i, 0<f i ∧ f i≤240 ∧ f i*w ≤ 122683392) ∧
    IsLeast (Set.range f) a ∧ r<311040 ∧ Admissible f r ∧
    z+1≤J ∧ J+c=y+z ∧
    (c+1)^3+2*(∑ i, f i^3)*w^3+2^29 ≤ y^3 ∧
    (y+1)^3 ≤ (c+1)^3+(2*(∑ i, f i^3)+6*a^3)*w^3 ∧
    J*(6*x^2+1)+2*J^3*s^2 ≡ 24*33554432*e+6*x*J^2*s+
      4*(∑ i, f i^3)*w^3*s^2+2*(∑ i, f i)*w+12*w*r [MOD 12*w*311040]

def FiniteCover : Prop :=
  ∀ y z s x e : ℕ, 60817408 ≤ y → y<122683392 → z<268435456 →
    s<199674999606639329280 → x<199674999606639329280 →
    e<199674999606639329280 → 2 ∣ s → Nat.Coprime s 15 → Witness y z s x e

private theorem least (f : Triple) : IsLeast (Set.range (coords f)) (fmin f) := by
  constructor
  · unfold fmin
    rcases le_total f.1 (min f.2.1 f.2.2) with h|h
    · exact ⟨0,(min_eq_left h).symm⟩
    rw [min_eq_right h]
    rcases le_total f.2.1 f.2.2 with k|k
    · exact ⟨1,(min_eq_left k).symm⟩
    exact ⟨2,(min_eq_right k).symm⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨a,b,c⟩ := Grid.min_le f
    fin_cases i
    · exact a
    · exact b
    · exact c

private theorem sums {f : Fin 3 → ℕ} {g : Triple} {σ : Equiv.Perm (Fin 3)}
    (eq : ∀ i, f (σ i) = coords g i) :
    (∑ i, f i^3) = cubes g ∧ (∑ i, f i) = tot g := by
  constructor
  · rw [← Equiv.sum_comp σ]
    simp [eq,coords,cubes,Fin.sum_univ_succ,add_assoc]
  · rw [← Equiv.sum_comp σ]
    simp [eq,coords,tot,Fin.sum_univ_succ,add_assoc]

theorem exact_witness {y z s x e : ℕ} : Witness y z s x e ↔ Grid.PaperPoint y z s x e := by
  constructor
  · rintro ⟨w,J,c,a,r,f,hw,hd,hf,ha,hr,⟨g,σ,eq,trial⟩,hj,hc,lo,hi,cong⟩
    obtain ⟨D,U⟩ := sums eq
    have rp : Set.range f = Set.range (coords g.f) := by
      rw [← show f ∘ σ = coords g.f from funext eq,Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
    rw [rp] at ha
    have ma : a = fmin g.f := ha.unique (least _)
    rw [ma,D] at hi
    rw [D] at lo
    rw [D,U] at cong
    have b (i : Fin 3) := hf (σ i)
    simp only [eq] at b
    have b₀ : 0<g.f.1 ∧ g.f.1≤240 ∧ g.f.1*w ≤ 122683392 := b 0
    have b₁ : 0<g.f.2.1 ∧ g.f.2.1≤240 ∧ g.f.2.1*w ≤ 122683392 := b 1
    have b₂ : 0<g.f.2.2 ∧ g.f.2.2≤240 ∧ g.f.2.2*w ≤ 122683392 := b 2
    obtain ⟨m₀,m₁,m₂⟩ := Grid.min_le g.f
    exact ⟨g,w,J,r,hw,hd,by unfold fmax; omega,
      ⟨by unfold fmin; omega,m₀,m₁,m₂,b₀.2.2,b₁.2.2,b₂.2.2,c,hj,hc,lo,hi⟩,hr,cong,trial⟩
  · rintro ⟨g,w,J,r,hw,hd,hmax,⟨hp,ha,hb,hc,ba,bb,bc,c,hj,hj',lo,hi⟩,hr,cong,trial⟩
    obtain ⟨D,U⟩ := sums (g:=g.f) (f:=coords g.f) (σ:=Equiv.refl _) (fun _ => rfl)
    rw [← D,← U] at cong
    rw [← D] at lo hi
    refine ⟨w,J,c,fmin g.f,r,coords g.f,hw,hd,?_,least g.f,hr,
      ⟨g,Equiv.refl _,fun _ => rfl,trial⟩,hj,hj',lo,hi,cong⟩
    intro i
    unfold fmax at hmax
    fin_cases i <;> simp [coords] <;> omega

theorem vector_cover (tiles : Tiles 0 15104) : FiniteCover := by
  intro y z s x e hy hy' hz _ _ _ h2 hc
  exact exact_witness.mpr (Grid.paper_cover tiles hy hy' hz h2 hc)

theorem cover_to_H3 (cover : FiniteCover) : H3 := by
  intro y z s x e hy hy' hz hs hx he h2 h3 h5
  have cp {p : ℕ} (hp : p.Prime) (h : s%p≠0) : s.Coprime p := by
    rcases Nat.coprime_or_dvd_of_prime hp s with t|t
    · exact t.symm
    exact (h (Nat.mod_eq_zero_of_dvd t)).elim
  have c15 : s.Coprime 15 := (cp Nat.prime_three h3).mul_right (cp (by decide : Nat.Prime 5) h5)
  exact Grid.paper_point_implies_point (exact_witness.mp
    (cover y z s x e hy hy' hz hs hx he (Nat.dvd_of_mod_eq_zero h2) c15))

theorem large_from_cover (cover : FiniteCover) (n : ℕ) (hn : 2^80 ≤ n) : Positive 7 n :=
  large_pos Mordell.h2 (cover_to_H3 cover) n hn

theorem direct_witness {B : Direct.Rectangle} {x e s y z : ℕ}
    (pass : Direct.Passes B) (hy : Direct.Contains B y z x)
    (even : s%2=0) (h3 : s%3 ≠ 0) (h5 : s%5 ≠ 0) : Witness y z s x e :=
  exact_witness.mpr (Direct.direct_sound pass hy even h3 h5)

end Octahedral.Paper
