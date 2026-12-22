import GridDerivative
import GridLanes

/-!
Packing the four corner tests and the derivative test. All successful
jobs receive exactly the table mask for their states at five.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


def packedLo (l : List ℕ) (J L : ℕ) :=
  roll l loBase + J*roll l twice + J*J*J*roll l (fun _ => 1) -
    J*J*roll l once - L*roll l (fun _ => 1)

def packedHi (l : List ℕ) (J U : ℕ) :=
  roll l hiBase + J*J*roll l once + U*roll l (fun _ => 1) -
    J*roll l twice - J*J*J*roll l (fun _ => 1)

private theorem broadcast (l : List ℕ) (n : ℕ) :
    n * roll l (fun _ => 1) = roll l (fun _ => n) := by
  rw [roll_mul]
  simp only [mul_one]

theorem pack_low {wd : ℕ} (a : Admitted wd) (l : List ℕ) :
    packedLo l (shift wd) (lowLimit wd) =
    roll l (cubicLo (shift wd) (lowLimit wd)) := by
  unfold packedLo
  rw [Nat.sub_sub,broadcast,broadcast,roll_mul,roll_mul,roll_add,roll_add,roll_add]
  exact roll_sub (f:=fun t => loPlus t (shift wd)) (g:=fun t => loMinus t (shift wd) (lowLimit wd))
    (fun t => (safe a t).loss)

theorem pack_high {wd : ℕ} (a : Admitted wd) (l : List ℕ) :
    packedHi l (shift wd) (highLimit wd) =
    roll l (cubicHi (shift wd) (highLimit wd)) := by
  unfold packedHi
  rw [Nat.sub_sub,broadcast,broadcast,roll_mul,roll_mul,roll_add,roll_add,roll_add]
  exact roll_sub (f:=fun t => hiPlus t (shift wd) (highLimit wd)) (g:=fun t => hiMinus t (shift wd))
    (fun t => (safe a t).gain)

def parallelMask (l : List ℕ) (wd : ℕ) :=
  let J := shift wd
  let p := dp wd
  let d := da wd
  let r := roll l (fun _ => 1)
  let t := (bif Nat.ble p 7 then r else roll l exactA) <<< 94
  let DA := (roll l residueA &&& (spanBits p * r)) ^^^ ((d%2^p)*r)
  let cmp := roll l cmpBase - J*r
  let lo := packedLo l J (lowLimit wd)
  let hi := packedHi l J (highLimit wd)
  ((t &&& ((r <<< 94) - DA) &&& cmp &&& (roll l floorBase + J*r) &&& lo &&& hi) >>> 94) *
    fiveSet wd

def gate (wd t : ℕ) :=
  enough (dp wd) t && (compareA (dp wd) (da wd) t).testBit 94 &&
    (nextTo (shift wd) t).testBit 94 && (above (shift wd) t).testBit 94 &&
    (cubicLo (shift wd) (lowLimit wd) t).testBit 94 &&
    (cubicHi (shift wd) (highLimit wd) t).testBit 94

theorem allowed_eq (l : List ℕ) (e : Evidence) (wd : ℕ) :
    allowed (makeBundle l e) wd =
    (bif admissible wd then parallelMask l wd else 0) := by
  simp only [allowed,one_shift]
  rfl

theorem parallel_eq {wd : ℕ} (a : Admitted wd) (l : List ℕ) :
    parallelMask l wd = roll l (fun t => bif gate wd t then fiveSet wd else 0) := by
  have cn : roll l cmpBase - shift wd * roll l (fun _ => 1) = roll l (nextTo (shift wd)) := by
    rw [broadcast]
    exact roll_sub (f:=cmpBase) (g:=fun _ => shift wd) (fun t => (safe a t).shift)
  have fl : roll l floorBase + shift wd * roll l (fun _ => 1) = roll l (above (shift wd)) := by
    rw [broadcast,roll_add]
    rfl
  unfold parallelMask
  dsimp only
  rw [roll_flags,roll_compareA _ _ _ a.dp_le,cn,fl,pack_low a,pack_high a]
  rw [roll_gate (fits_compareA _ _),
      roll_gate (f:=nextTo (shift wd)) (fun t => (safe a t).cmp),
      roll_gate (f:=above (shift wd)) (fun t => (safe a t).low),
      roll_gate (f:=cubicLo (shift wd) (lowLimit wd)) (fun t => (safe a t).bot),
      roll_gate (f:=cubicHi (shift wd) (highLimit wd)) (fun t => (safe a t).top)]
  exact roll_extract (b:=gate wd) _

theorem five_bound (wd : ℕ) : fiveSet wd < 2^50 := by
  unfold fiveSet
  exact fetch_lt ..

theorem allowed_sound {wd t X y z i n : ℕ} {l : List ℕ} {e : Evidence}
    (inside : Inside t y z) (der : CompatibleA t X)
    (pos : l[i]? = some t) (lt : n<96)
    (hit : (allowed (makeBundle l e) wd).testBit (96*i+n)) :
    Admitted wd ∧
    Region (chosen wd).f (fmin (chosen wd).f) (scale wd) (shift wd) y z ∧
    6*X^2+1 ≡ da wd [MOD 2^dp wd] ∧ (fiveSet wd).testBit n = true := by
  rw [allowed_eq] at hit
  obtain ⟨adm,hit⟩ := hit_guard hit
  have a := decode adm
  have width : Fits (fun t => bif gate wd t then fiveSet wd else 0) := by
    intro t
    change (bif gate wd t then fiveSet wd else 0) < 2^96
    cases gate wd t
    · exact (by decide : 0 < (2:ℕ)^96)
    · exact (five_bound wd).trans (by decide)
  rw [parallel_eq a,roll_bit width pos lt] at hit
  obtain ⟨ok,h5⟩ := hit_guard hit
  simp only [gate,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨pr,eq⟩,c⟩,b⟩,bot⟩,top⟩ := ok
  exact ⟨a,unpack_region a inside c b bot top,derivative_match a.dp_le der pr eq,h5⟩

end Octahedral.Grid
