import PrecisionLift
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms

/-!
The finite-prime-power formulation implies the usual p-adic one,
even when the approximations at different precisions were selected
independently. Use compactness of the domain of the polynomial.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Octahedral.PadicBridge

open PadicInt

variable {p : ℕ} [hp : Fact p.Prime]

theorem truncate {i j : ℕ} (le : i≤j) {x y : ℤ_[p]}
    (same : toZModPow j x = toZModPow j y) :
    toZModPow i x = toZModPow i y := by
  rw [← zmod_cast_comp_toZModPow i j le]
  simp only [RingHom.comp_apply,same]

theorem compact_lift {T : Type} [TopologicalSpace T] [CompactSpace T]
    (f : T → ℤ_[p]) (hf : Continuous f) (z : ℤ_[p])
    (approx : ∀ i : ℕ, ∃ x : T, toZModPow i (f x) = toZModPow i z) :
    ∃ x : T, f x = z := by
  let t := fun i : ℕ => {x : T | toZModPow i (f x) = toZModPow i z}
  have dec (i : ℕ) : t (i+1) ⊆ t i := fun _ h => truncate (Nat.le_succ i) h
  have cl (i : ℕ) : IsClosed (t i) := by
    have e : t i = {x : T | ‖f x - z‖ ≤ (p:ℝ)^(-(i:ℤ))} := by
      ext x
      change toZModPow i (f x) = toZModPow i z ↔ ‖f x-z‖ ≤ _
      rw [norm_le_pow_iff_mem_span_pow,← ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero]
    rw [e]
    exact isClosed_le (hf.sub continuous_const).norm continuous_const
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    dec (fun i => approx i) (cl 0).isCompact cl
  exact ⟨x,ext_of_toZModPow.mp (Set.mem_iInter.mp hx)⟩

/-- The square-unit lemma, for arbitrary p-adic integers. -/
theorem unit_square (z : ℤ_[p]) (h : toZModPow (eps p) z = 1) :
    ∃ x : ℤ_[p], x^2 = z := by
  refine compact_lift (fun x => x^2) (continuous_id.pow 2) z ?_
  intro i
  let k := eps p + i
  let w := (toZModPow k z).val
  have e : toZModPow k (w : ℤ_[p]) = toZModPow k z := by
    rw [map_natCast]
    exact ZMod.natCast_zmod_val _
  have h0 := truncate (show eps p ≤ k from Nat.le_add_right _ _) e
  rw [h,map_natCast] at h0
  have hw : 0+1 ≡ w [MOD p^eps p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [zero_add,Nat.cast_one] using h0.symm
  obtain ⟨y,hy⟩ := square_lift hp.out hp.out.not_dvd_one hw i
  refine ⟨y,Eq.trans ?_ (truncate (show i≤k from Nat.le_add_left ..) e)⟩
  have v := (ZMod.natCast_eq_natCast_iff ..).mpr hy
  rw [one_mul,zero_add,Nat.cast_pow] at v
  simpa only [map_pow,map_natCast] using v

def Soluble (A B C n : ℕ) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ x y z : ℤ_[p], A*x^2+B*y^2+C*z^2 = (n:ℤ_[p])

theorem prime_iff (A B C n : ℕ) :
    Soluble A B C n p ↔ ∀ i, HasMod A B C n (p^i) := by
  constructor
  · rintro ⟨x,y,z,h⟩ i
    refine ⟨(toZModPow i x).val,(toZModPow i y).val,(toZModPow i z).val,?_⟩
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    simpa only [map_pow,map_add,map_mul,map_natCast] using congrArg (toZModPow i) h
  · intro h
    let F := fun v : ℤ_[p] × ℤ_[p] × ℤ_[p] =>
      A*v.1^2+B*v.2.1^2+C*v.2.2^2
    have hf : Continuous F :=
      ((continuous_const.mul (continuous_fst.pow 2)).add
        (continuous_const.mul ((continuous_fst.comp continuous_snd).pow 2))).add
        (continuous_const.mul ((continuous_snd.comp continuous_snd).pow 2))
    suffices ∃ v, F v = (n : ℤ_[p]) by
      obtain ⟨v,hv⟩ := this
      exact ⟨v.1,v.2.1,v.2.2,hv⟩
    apply compact_lift F hf
    intro i
    obtain ⟨x,y,z,e⟩ := h i
    refine ⟨⟨x,y,z⟩,?_⟩
    have he := (ZMod.natCast_eq_natCast_iff ..).mpr e
    push_cast at he
    simpa only [F,map_add,map_mul,map_pow,map_natCast] using he

end Octahedral.PadicBridge
