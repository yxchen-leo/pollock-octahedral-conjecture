import PadicBridge
import JonesPallTable
import GridPaper

/-!
Paper §3. The usual p-adic interpretation of regularity and the
compatibility corollary with an explicit permutation of the indices.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Paper

open Transfer PadicBridge

def everywhere (f : Triple) (n : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Soluble f.1 f.2.1 f.2.2 n p

theorem local_iff (f : Triple) (n : ℕ) : Local f n ↔ everywhere f n := by
  constructor
  · intro h p hp
    apply (prime_iff ..).mpr
    exact fun k => h _ (pow_pos hp.out.pos k)
  · intro h
    apply all_moduli
    intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    exact (prime_iff ..).mp (h p)

theorem jones_pall {f : Triple} (hf : f ∈ Seven.tableI) (n : ℕ) (h : everywhere f n) :
    ∃ x y z : ℤ, (n:ℤ) = f.1*x^2 + f.2.1*y^2 + f.2.2*z^2 := by
  obtain ⟨x,y,z,e⟩ := Seven.tableI_regular f hf n ((local_iff ..).mpr h)
  exact ⟨x,y,z,by exact_mod_cast e⟩

private theorem reduce_lifts {h n m d : ℕ} {g : Triple} (hd : m ∣ 311040)
    (u : Grid.Lifts h g d m (n%311040)) : Grid.Lifts h g d m n := by
  intro t ht e
  exact u t ht (e.trans ((Nat.mod_modEq _ _).of_dvd hd).symm)

theorem compatible_diagonal {e : Grid.Entry} {n : ℕ} (h : Grid.Local e (n%311040)) :
    Represented e.f n := by
  obtain ⟨s,⟨mem,div,ha,hb,hc⟩,two,three,five⟩ := h
  obtain ⟨x,y,z,he⟩ := Mordell.h2 s.g.1 s.g.2.1 s.g.2.2 s.h n mem div
    (reduce_lifts (by decide) two) (reduce_lifts (by decide) three) (reduce_lifts (by decide) five)
  refine ⟨s.roots.1*x,s.roots.2.1*y,s.roots.2.2*z,?_⟩
  unfold val
  rw [he,mul_pow,mul_pow,mul_pow,← mul_assoc e.f.1,← mul_assoc e.f.2.1,
    ← mul_assoc e.f.2.2,ha,hb,hc]
  ring

def coords (f : Triple) : Fin 3 → ℕ := ![f.1,f.2.1,f.2.2]

def Admissible (f : Fin 3 → ℕ) (r : ℕ) : Prop :=
  ∃ (e : Grid.Entry) (σ : Equiv.Perm (Fin 3)), (∀ i, f (σ i) = coords e.f i) ∧ Grid.Local e r

theorem local_corollary {f : Fin 3 → ℕ} {n : ℕ} (h : Admissible f (n%311040)) :
    ∃ X : Fin 3 → ℤ, (n:ℤ) = ∑ i, (f i:ℤ)*(X i)^2 := by
  obtain ⟨e,σ,hs,he⟩ := h
  obtain ⟨x,y,z,v⟩ := compatible_diagonal he
  let Y : Fin 3 → ℤ := ![x,y,z]
  refine ⟨Y ∘ σ.symm,?_⟩
  rw [← Equiv.sum_comp σ]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,hs]
  have g : n = e.f.1*x^2+e.f.2.1*y^2+e.f.2.2*z^2 := v
  simp [Fin.sum_univ_succ,coords,Y,g,add_assoc]

end Octahedral.Paper
