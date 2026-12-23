module
public import GridEngine

/-!
Count the leaves needed to cover a tile. The first complete mask ends
the search. A missing branch costs more than the total budget. Each
slice still needs its original kernel proof of Checked.
-/

@[expose] public section
set_option autoImplicit false
namespace Octahedral.Grid.Squares

noncomputable def leaves (js : List Nat) : Nat → Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat)
    (fun _ _ _ _ => 230958) fun _ go y z e seen =>
      let now := Nat.lor seen (collect js (address y z e))
      let d := Nat.sub e 1
      let w := Nat.shiftLeft 1 d
      bif Nat.beq (Nat.land now target) target then 1
      else Nat.add (Nat.add (go y z d now) (go y (Nat.add z w) d now))
        (Nat.add (go (Nat.add y w) z d now) (go (Nat.add y w) (Nat.add z w) d now))

def fuel (i : Nat) := bif Nat.beq i 5770 then 12 else 7

def Limited (i n : Nat) : Prop :=
  ∃ L : List Slice, AllChecked L ∧
    leaves (L.flatMap jobs) (fuel i) (tileY i) (tileZ i) 20 0 ≤ n

inductive Budget : Nat → Nat → Nat → Prop where
  | single {i n : Nat} : Limited i n → Budget i (i+1) n
  | join {a b c n m : Nat} : Budget a b n → Budget b c m → Budget a c (n+m)

end Octahedral.Grid.Squares
