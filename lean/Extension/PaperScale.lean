import PaperFinite

/-!
The distinctions between closed and open ends in Section 5.
First prove uniqueness of the scale and the permutation property at
powers of two. The shift theorem works for every starting integer a.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Octahedral.Paper

def Scale (n d : ℕ) : Prop := 4*(2^d)^3 ≤ n ∧ n < 32*(2^d)^3

private theorem disjoint {n d e : ℕ} (h : Scale n d) (g : Scale n e) : ¬d<e := by
  intro lt
  have le : (2^(d+1))^3 ≤ (2^e)^3 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) lt) _
  rw [pow_succ 2 d,mul_pow] at le
  have := h.2
  have := g.1
  omega

theorem scale_unique {n : ℕ} (hn : 2^80 ≤ n) :
    ∃! d : ℕ, Scale n d := by
  obtain ⟨k,_,lo,hi⟩ := choose_scale n hn
  have p : Scale n (25+k) := by unfold Scale; rw [pow_add]; exact ⟨lo,hi⟩
  exact ⟨25+k,p,fun d g => le_antisymm (le_of_not_gt (disjoint p g)) (le_of_not_gt (disjoint g p))⟩

theorem scale_lower {d n : ℕ} (hn : 2^80 ≤ n) (h : Scale n d) : 26 ≤ d := by
  by_contra! hd
  have lo : (2^d)^3 ≤ (2^25)^3 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) _
  have := h.2
  omega

theorem cancel_oct {x y : ℕ} (k : ℕ) :
    octahedral x ≡ octahedral y [MOD 2^k] ↔ x ≡ y [MOD 2^k] := by
  have a (t : ℕ) : 3*(octahedral t:ℤ) = 2*(t:ℤ)^3+t := by exact_mod_cast oct_scale t
  have e : 3*((octahedral y:ℤ)-octahedral x) =
      (1+2*((x:ℤ)^2+x*y+(y:ℤ)^2))*((y:ℤ)-x) := by
    rw [mul_sub,a,a]; ring
  have odd : IsCoprime (2:ℤ) (1+2*((x:ℤ)^2+x*y+(y:ℤ)^2)) :=
    ⟨-((x:ℤ)^2+x*y+(y:ℤ)^2),1,by ring⟩
  have c : IsCoprime (2:ℤ) 3 := ⟨-1,1,by decide⟩
  rw [← Int.natCast_modEq_iff,← Int.natCast_modEq_iff (a:=x),
      Int.modEq_iff_dvd,Int.modEq_iff_dvd]
  push_cast
  constructor
  · intro h
    apply odd.pow_left.dvd_of_dvd_mul_left
    rw [← e]
    exact dvd_mul_of_dvd_right h _
  · intro h
    apply c.pow_left.dvd_of_dvd_mul_left
    rw [e]
    exact dvd_mul_of_dvd_right h _

def octMap (k : ℕ) (x : Fin (2^k)) : Fin (2^k) :=
  ⟨octahedral x.val % 2^k,Nat.mod_lt _ (by positivity)⟩

theorem oct_bijective (k : ℕ) : Function.Bijective (octMap k) := by
  have inj : Function.Injective (octMap k) := by
    intro x y eq
    apply Fin.ext
    exact ((cancel_oct k).mp (show octahedral x.val ≡ octahedral y.val [MOD 2^k] from
      congrArg Fin.val eq)).eq_of_lt_of_lt x.isLt y.isLt
  exact ⟨inj,Finite.surjective_of_injective inj⟩

theorem shift_unique (n a k : ℕ) :
    ∃! x : ℕ, a ≤ x ∧ x < a+2^k ∧ octahedral x ≡ n [MOD 2^k] := by
  let N := 2^k
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨t,he⟩ := (oct_bijective k).2 ⟨n%N,Nat.mod_lt n hN⟩
  have e : octahedral t.val ≡ n [MOD N] := congrArg Fin.val he
  let d := t.val+N - a%N
  have hd : a+d ≡ t.val [MOD N] := by
    apply (((Nat.mod_modEq a N).symm).add_right d).trans
    rw [show a%N+d=t.val+N by unfold d; have := Nat.mod_lt a hN; omega]
    exact Nat.add_mod_right _ _
  let x := a+d%N
  have hx : x ≡ t.val [MOD N] := ((Nat.mod_modEq d N).add_left a).trans hd
  have eq := ((cancel_oct k).mpr hx).trans e
  have low : a ≤ x := Nat.le_add_right _ _
  have high : x < a+N := Nat.add_lt_add_left (Nat.mod_lt d hN) a
  refine ⟨x,⟨low,high,eq⟩,?_⟩
  rintro y ⟨yl,yh,ye⟩
  have h : a+(y-a) ≡ a+(x-a) [MOD N] := by
    rw [Nat.add_sub_of_le yl,Nat.add_sub_of_le low]
    exact (cancel_oct k).mp (ye.trans eq.symm)
  have u := (Nat.ModEq.add_left_cancel' a h).eq_of_lt_of_lt (by change y<a+N at yh; omega) (by omega)
  omega

end Octahedral.Paper
