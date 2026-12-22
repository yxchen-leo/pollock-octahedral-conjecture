import GridBits

/-! Direct residue checks for the five-adic lookup table. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
namespace Octahedral.Grid

local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊖ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊟ " => Nat.mod
local infixl:70 " ⊡ " => Nat.div
local infixl:55 " ⋎ " => Nat.lor
local infixl:56 " ⋏ " => Nat.land
local infixl:67 " ▷ " => Nat.shiftRight
local infixl:67 " ◁ " => Nat.shiftLeft

def tab5 (ma j g u d : Nat) :=
  fetch fifths 50 (j ⊞ 5 ⊠ (u ⊞ 5 ⊠ (d ⊞ 5 ⊠ (g ⊖ 1 ⊞ 4 ⊠ ma))))

def state5 (E X S : Nat) := (E ⊠ 5 ⊞ X) ⊠ 2 ⊞ (S ⊖ 1)
def left5 (j X S : Nat) :=
  j ⊠ (6 ⊠ X ⊠ X ⊞ 1) ⊞ 2 ⊠ j ⊠ j ⊠ j ⊠ S ⊠ S
def right5 (j u d E X S : Nat) :=
  24 ⊠ E ⊞ 6 ⊠ X ⊠ j ⊠ j ⊠ S ⊞ 4 ⊠ d ⊠ S ⊠ S ⊞ 2 ⊠ u
def row5 (ma j g u d E X S : Nat) : Bool :=
  let a := left5 j X S
  let b := right5 j u d E X S
  let m := (a ⊞ 10000 ⊖ b) ⊠ Nat.pow (12 ⊠ g) 3 ⊟ 5
  Nat.beq (pick (tab5 ma j g u d) (state5 E X S) 1) 0 ||
    (Nat.beq (pick ma m 1) 1 && Nat.beq (a ⊟ 5) ((b ⊞ 12 ⊠ g ⊠ m) ⊟ 5))

def check5 (ma j : Nat) : Bool :=
  (List.range 4).all fun g => (List.range 5).all fun u =>
  (List.range 5).all fun d => (List.range 5).all fun E =>
  (List.range 5).all fun X => (List.range 2).all fun s =>
    row5 ma j (g+1) u d E X (s+1)

def test5 (ma : Nat) := (List.range 5).all (check5 ma)

private theorem checked_12 : test5 12 = true := by
  decide +kernel

private theorem checked_18 : test5 18 = true := by
  decide +kernel

private theorem checked_19 : test5 19 = true := by
  decide +kernel

private theorem checked_30 : test5 30 = true := by
  decide +kernel

private theorem checked_31 : test5 31 = true := by
  decide +kernel

theorem five_verified {ma j g u d E X S : Nat}
    (hm : ma=12 ∨ ma=18 ∨ ma=19 ∨ ma=30 ∨ ma=31)
    (hj : j<5) (hg : 0<g) (hg' : g<5) (hu : u<5) (hd : d<5) (he : E<5) (hx : X<5)
    (hs : 0<S) (hs' : S≤2)
    (hit : (tab5 ma j g u d).testBit (state5 E X S)) :
    ∃ m : Nat, ma.testBit (m%5) ∧
      left5 j X S%5=(right5 j u d E X S + 12*g*m)%5 := by
  have ok : test5 ma := by
    rcases hm with h|h|h|h|h
    · exact h.symm ▸ checked_12
    · exact h.symm ▸ checked_18
    · exact h.symm ▸ checked_19
    · exact h.symm ▸ checked_30
    · exact h.symm ▸ checked_31
  unfold test5 check5 at ok
  simp only [List.all_eq_true,List.mem_range] at ok
  have e := ok j hj (g-1) (by omega) u hu d hd E he X hx (S-1) (by omega)
  rw [Nat.sub_add_cancel hg,Nat.sub_add_cancel hs] at e
  unfold row5 at e
  rw [Bool.or_eq_true] at e
  rcases e with z|h
  · have a := eq_test z
    have b := (bit_one ..).mpr hit
    exact False.elim ((by decide : (0:Nat) ≠ 1) (a.symm.trans b))
  rw [Bool.and_eq_true] at h
  obtain ⟨a,b⟩ := h
  let m := ((left5 j X S + 10000 - right5 j u d E X S)*(12*g)^3)%5
  refine ⟨m,?_,eq_test b⟩
  rw [show m%5=m from Nat.mod_mod _ _]
  exact (bit_one ..).mp (eq_test a)

end Octahedral.Grid
