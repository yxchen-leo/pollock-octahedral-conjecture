module
public import GridData

/-!
A kernel-reducible verifier. Its input consists of ordinary numbers. A
tile is a square of side 2^20 in the integer grid. Each smaller job
specifies a dyadic square, a derivative class and a subset of the 50
states at five. Geometry uses lanes of 96 bits, one per job.

One frame refines the three roots by one digit each. After choosing
the sum of the new digits modulo three, an arm may work with just one
root. Missing children and exhausted recursion yield the empty mask.
-/
@[expose] public section
set_option autoImplicit false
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
structure Bundle where
  ones : Nat
  deriv : Nat
  rich : Nat
  cmp : Nat
  floor : Nat
  lo : Nat
  l2 : Nat
  l1 : Nat
  hi : Nat
  h2 : Nat
  h1 : Nat
  atoms : Nat
  tape : Nat
  frames : Nat
  root : Nat

structure Evidence where
  atoms : Nat
  tape : Nat
  frames : Nat
  root : Nat

abbrev Slice := Nat × Nat

def pick (x i m : Nat) := (x ▷ i) ⋏ m
def spanBits (i : Nat) := (1 ◁ i) ⊖ 1
def obtainPage (x w n : Nat) := pick x (n ⊠ w) (spanBits w)
def page (x w : Nat) : Nat → Nat
  | 0 => obtainPage x w 0
  | n+1 => obtainPage x w (n ⊞ 1)
def fetch (x w index : Nat) :=
  pick (page x (w ⊠ 32) (index ▷ 5)) ((index ⋏ 31) ⊠ w) (spanBits w)
/-- A job has a 60-bit address, a 9-bit derivative residue, a precision
flag and its 50 required bits. -/
def baseY (t : Nat) := t ⋏ 134217727
def baseZ (t : Nat) := pick t 27 268435455
def side (t : Nat) := 1 ◁ ((pick t 55 31) ⊟ 21)
def residueA (t : Nat) := pick t 60 511
def exactA (t : Nat) := pick t 69 1
def requested (t : Nat) := pick t 70 1125899906842623
def jobs (q : Slice) : List Nat :=
  (List.range q.1).map (fun i => fetch q.2 120 i)
def roll (l : List Nat) (f : Nat → Nat) : Nat :=
  l.foldr (fun j n => f j ⊞ (n ◁ 96)) 0

def cornerA (t : Nat) := baseY t ⊞ baseZ t ⊞ side t
def guard : Nat := 1 ◁ 94
def makeBundle (l : List Nat) (e : Evidence) : Bundle :=
  ⟨roll l (fun _ => 1), roll l residueA, roll l exactA,
   roll l (fun t => guard ⊞ baseY t ⊞ baseZ t),
   roll l (fun t => guard ⊖ (baseZ t ⊞ side t)),
   roll l (fun t => guard ⊞ Nat.pow (baseY t) 3 ⊖ Nat.pow (cornerA t) 3),
   roll l (fun t => 3 ⊠ Nat.pow (cornerA t) 2), roll l (fun t => 3 ⊠ cornerA t),
   roll l (fun t => guard ⊞ Nat.pow (cornerA t) 3 ⊖ Nat.pow (baseY t ⊞ side t) 3),
   roll l (fun t => 3 ⊠ Nat.pow (cornerA t) 2), roll l (fun t => 3 ⊠ cornerA t),
   e.atoms,e.tape,e.frames,e.root⟩

def item (word : Nat) := fetch book 932 (word ⋏ 2047)
def uSum (word : Nat) := pick (item word) 16 1023
def dSum (word : Nat) := pick (item word) 26 67108863
def dex (word : Nat) := pick word 11 31
def bex (word : Nat) := pick word 16 15
def nj (word : Nat) := pick word 20 536870911
def fiveSet (wd : Nat) :=
  let a := (1 ◁ (4 ⊖ (dex wd ⋏ 3))) ⊟ 5
  let j := nj wd ⊠ a ⊟ 5
  let g := Nat.pow 3 (bex wd) ⊠ a ⊟ 5
  let u := uSum wd ⊠ g ⊟ 5
  let d := dSum wd ⊠ g ⊠ g ⊠ g ⊟ 5
  let mask := item wd ▷ 927
  fetch fifths 50 (j ⊞ 5 ⊠ (u ⊞ 5 ⊠ (d ⊞ 5 ⊠ (g ⊖ 1 ⊞ 4 ⊠ mask))))

def admissible (wd : Nat) : Bool :=
  let d := dex wd
  let b := bex wd
  let q := Nat.pow 3 b
  let W := 1 ◁ (25 ⊖ d)
  let w := W ⊠ q
  let n := nj wd
  let J := n ⊠ W
  let p := pick wd 49 15
  let a := pick wd 53 511
  let h := pick wd 62 15
  let m := pick wd 66 255
  let u := 1 ◁ h
  let raw := item wd
  let small := raw ⋏ 255
  let big := pick raw 8 255
  Nat.ble (wd ⋏ 2047) 1492 && Nat.ble 1 small && Nat.ble d 25 && Nat.ble b 13 && Nat.ble J 402653184 &&
     Nat.ble (big ⊠ w) 122683392 && Nat.ble h 8 && Nat.ble p 9 &&
     Nat.ble h (d ⊞ 1) && Nat.ble h (27 ⊖ d) &&
     Nat.beq (n ⋏ 1) 0 && Nat.beq ((n ◁ p) ⊟ (4 ⊠ u)) 0 &&
     Nat.beq (n ⊠ a ⊟ (4 ⊠ u)) ((2 ⊠ uSum wd ⊞ 12 ⊠ m) ⊠ q ⊟ (4 ⊠ u)) &&
     Nat.beq (pick raw (51 ⊞ u ⊞ m ⊟ u) 1) 1

def allowed (s : Bundle) (wd : Nat) :=
  let d := dex wd
  let b := bex wd
  let W := 1 ◁ (25 ⊖ d)
  let w := W ⊠ Nat.pow 3 b
  let J := nj wd ⊠ W
  let p := pick wd 49 15
  let a := pick wd 53 511
  let small := item wd ⋏ 255
  bif admissible wd then
    let L := 2 ⊠ dSum wd ⊠ w ⊠ w ⊠ w ⊞ 536870912
    let U := (2 ⊠ dSum wd ⊞ 6 ⊠ small ⊠ small ⊠ small) ⊠ w ⊠ w ⊠ w
    let J2 := J ⊠ J
    let J3 := J2 ⊠ J
    let r := s.ones
    let t := (bif Nat.ble p 7 then r else s.rich) ◁ 94
    let DA := Nat.xor (s.deriv ⋏ (spanBits p ⊠ r)) ((a ⊟ (1 ◁ p)) ⊠ r)
    let cmp := s.cmp ⊖ J ⊠ r
    let lo := s.lo ⊞ J ⊠ s.l2 ⊞ J3 ⊠ r ⊖ J2 ⊠ s.l1 ⊖ L ⊠ r
    let hi := s.hi ⊞ J2 ⊠ s.h1 ⊞ U ⊠ r ⊖ J ⊠ s.h2 ⊖ J3 ⊠ r
    (((t ⋏ ((r ◁ 94) ⊖ DA) ⋏ cmp ⋏ (s.floor ⊞ J ⊠ r) ⋏ lo ⋏ hi) ▷ 94) ⊠ fiveSet wd)
  else 0

def test3 (wd cap K r Y P m : Nat) : Bool :=
  let q := Nat.pow 3 (bex wd)
  let v := 1 ◁ dex wd
  let n := nj wd
  let g := K ⊡ q
  let R := 3 ⊠ g
  let au := 2 ⊠ uSum wd
  let z := n ⊞ v ⊠ (3 ⊠ K ⊖ r)
  let t := z ⊡ q
  let L := v ⊠ v ⊠ (t ⊠ P ⊞ 6 ⊠ t ⊠ Y ⊠ Y) ⊞ 2 ⊠ q ⊠ q ⊠ t ⊠ t ⊠ t
  let B := v ⊠ v ⊠ (au ⊠ P ⊞ 12 ⊠ m) ⊞ 6 ⊠ v ⊠ q ⊠ t ⊠ t ⊠ Y ⊞ 4 ⊠ q ⊠ q ⊠ dSum wd
  Nat.ble q K && Nat.ble g cap && Nat.beq (z ⊟ (3 ⊠ q)) (au ⊠ q ⊟ (3 ⊠ q)) &&
  Nat.beq (pick (item wd) (563 ⊞ (g ▷ 1) ⊞ m ⊟ g) 1) 1 &&
  (Nat.beq g 1 || Nat.beq (L ⊟ R) (B ⊟ R))

def single (s : Bundle) (cap K r Y P m : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let wd := fetch s.atoms 74 i
    bif test3 wd cap K r Y P m then allowed s wd else 0

noncomputable def runArm (s : Bundle) (cap Y P : Nat) : Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0) fun _ go K r p =>
    bif Nat.ble p 16777215 then single s cap K r Y P (p ▷ 16) (p ⋏ 65535) else
    let w := fetch s.tape 100 (p ⊖ 16777216)
    let h := w ⋏ 33554431
    let a := pick w 25 33554431
    let b := pick w 50 33554431
    let c := w ▷ 75
    let M := K ⊠ 3
    go K r h ⋎ (bif Nat.beq a 0 then go K r b ⋎ go K r c else
      go M r a ⋏ go M (r ⊞ M) b ⋏ go M (r ⊞ 2 ⊠ M) c)

noncomputable def group (s : Bundle) (next : Nat → Nat → Nat → Nat → Nat)
    (a b c M H P x code : Nat) :=
  let un := fun (r pos : Nat) => runArm s M ((H ⊞ M ⊖ r) ⊟ M) P 100 M r (pick code pos 33554431)
  let app := fun (r child pos : Nat) =>
    runArm s M ((H ⊞ M ⊖ r) ⊟ M) P 100 M (r ⊞ M ⊠ child) (pick code pos 33554431)
  let A0 := un a 0
  let A1 := app a 1 25
  let A2 := app a 2 50
  let B0 := un b 75
  let B1 := app b 1 100
  let B2 := app b 2 125
  let C0 := un c 150
  let C1 := app c 1 175
  let C2 := app c 2 200
  let cs := fun n => bif Nat.beq n 0 then C0 else bif Nat.beq n 1 then C1 else C2
  let f := fun i j h =>
    let z := (6 ⊞ x ⊖ i ⊖ j) ⊟ 3
    let off := pick code (225 ⊞ 25 ⊠ (3 ⊠ i ⊞ j)) 65535
    h ⋎ cs z ⋎ (bif Nat.beq off 0 then 0 else next (a ⊞ M ⊠ i) (b ⊞ M ⊠ j) (c ⊞ M ⊠ z) off)
  f 0 0 (A0 ⋎ B0) ⋏ f 0 1 (A0 ⋎ B1) ⋏ f 0 2 (A0 ⋎ B2) ⋏
    f 1 0 (A1 ⋎ B0) ⋏ f 1 1 (A1 ⋎ B1) ⋏ f 1 2 (A1 ⋎ B2) ⋏
    f 2 0 (A2 ⋎ B0) ⋏ f 2 1 (A2 ⋎ B1) ⋏ f 2 2 (A2 ⋎ B2)

noncomputable def frame (s : Bundle) : Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat) (fun _ _ _ _ _ => 0) fun _ go m a b c idx =>
    let code := fetch s.frames 1350 (idx ⊖ 1)
    let M := m ⊠ 3
    let H := (a ⊞ b ⊞ c) ⊡ 3
    let P := (2 ⊠ (a ⊠ b ⊞ b ⊠ c ⊞ c ⊠ a) ⊞ M ⊠ (6 ⊠ M) ⊖ 6 ⊠ H ⊠ H) ⊟ M
    let next := go M
    group s next a b c M H P 0 code ⋏
    group s next a b c M (H ⊞ m) P 1 (code ▷ 450) ⋏
    group s next a b c M (H ⊞ 2 ⊠ m) P 2 (code ▷ 900)
noncomputable def verdict (s : Bundle) :=
  runArm s 1 0 0 100 1 0 (s.root ⋏ 33554431) ⋎
  runArm s 1 0 0 100 1 1 (pick s.root 25 33554431) ⋎
  runArm s 1 0 0 100 1 2 (pick s.root 50 33554431) ⋎
  (bif Nat.beq (s.root ▷ 75) 0 then 0 else frame s 5 1 0 1 2 (s.root ▷ 75))
noncomputable def assess (q : Slice) (e : Evidence) : Bool :=
  let need := roll (jobs q) requested
  Nat.beq (verdict (makeBundle (jobs q) e) ⋏ need) need

def Checked (q : Slice) : Prop := ∃ e : Evidence, assess q e = true

inductive AllChecked : List Slice → Prop where
  | nil : AllChecked []
  | cons {q l} : Checked q → AllChecked l → AllChecked (q :: l)

def address (y z e : Nat) := y ⊞ (z ◁ 27) ⊞ (e ◁ 55)

def states (t : Nat) :=
  let a := residueA t
  let u := requested t ◁ (50 ⊠ a)
  bif Nat.beq (exactA t) 1 then u else
    bif Nat.ble a 127 then u ⋎ (u ◁ 6400) ⋎ (u ◁ 12800) ⋎ (u ◁ 19200) else 0

def collect (js : List Nat) (addr : Nat) : Nat :=
  js.foldr (fun t b => bif Nat.beq (t ⋏ 1152921504606846975) addr then states t ⋎ b else b) 0

/-- The 44 actual derivative classes, with all 50 states at each. -/
def target : Nat := 0xffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc00000000000000000000000000000000000000000000000000000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc00000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc00000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffc00000000000000000000000000000000000000000000000000000000000000ffffffffffffc000000000000

noncomputable def exhaust (js : List Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun _ _ _ _ => false) fun _ go y z e seen =>
      let now := seen ⋎ collect js (address y z e)
      let d := e ⊖ 1
      let w := 1 ◁ d
      Nat.beq (now ⋏ target) target ||
        (go y z d now && go y (z ⊞ w) d now &&
         go (y ⊞ w) z d now && go (y ⊞ w) (z ⊞ w) d now)

def tileY (i : Nat) := (58 ⊞ i ⊡ 256) ◁ 20
def tileZ (i : Nat) := (i ⊟ 256) ◁ 20

noncomputable def areaCheck (i : Nat) (l : List Slice) :=
  exhaust (l.flatMap jobs) 21 (tileY i) (tileZ i) 20 0

def Tile (i : Nat) : Prop := ∃ l : List Slice, AllChecked l ∧ areaCheck i l = true

def Tiles (a b : Nat) : Prop := ∀ i, a ≤ i → i < b → Tile i

theorem oneTile {a : Nat} (h : Tile a) : Tiles a (a+1) := by
  intro i l u
  have : i = a := Nat.le_antisymm (Nat.le_of_lt_succ u) l
  exact this.symm ▸ h

theorem glue {a b c : Nat} (h : Tiles a b) (k : Tiles b c) : Tiles a c := by
  intro i l u
  exact (Nat.lt_or_ge i b).elim (h i l) (fun g => k i g u)

end Octahedral.Grid
