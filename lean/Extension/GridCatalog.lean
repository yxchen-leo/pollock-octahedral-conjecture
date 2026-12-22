import GridEngine
import GridPoint
import LocalTable

/-!
Identification of the packed constants with the certified forms. The
table search may choose any row, but every field used by the verifier
has to describe that same row.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer

set_option maxRecDepth 16384

def fmin (f : Triple) := min f.1 (min f.2.1 f.2.2)
def fmax (f : Triple) := max f.1 (max f.2.1 f.2.2)

def checkEntry (i : ℕ) : Bool :=
  let w := fetch book 932 i
  let e := table.get i
  (w &&& 255 == fmin e.f) && (pick w 8 255 == fmax e.f) &&
  (pick w 16 1023 == tot e.f) && (pick w 26 67108863 == cubes e.f) &&
  (pick w 52 (spanBits 511) == e.two) && (pick w 563 (spanBits 364) == e.three) &&
  ((w >>> 927) == e.five) &&
  (e.five == 12 || e.five == 18 || e.five == 19 || e.five == 30 || e.five == 31)

set_option maxHeartbeats 40000000 in
private theorem whole : (List.range 1493).all checkEntry = true := by decide +kernel

def chosen (wd : ℕ) := table.get (wd &&& 2047)

structure Fields (wd : ℕ) : Prop where
  lo : item wd &&& 255 = fmin (chosen wd).f
  hi : pick (item wd) 8 255 = fmax (chosen wd).f
  u : uSum wd = tot (chosen wd).f
  d : dSum wd = cubes (chosen wd).f
  b2 : pick (item wd) 52 (spanBits 511) = (chosen wd).two
  b3 : pick (item wd) 563 (spanBits 364) = (chosen wd).three
  b5 : item wd >>> 927 = (chosen wd).five
  kinds : (chosen wd).five = 12 ∨ (chosen wd).five = 18 ∨ (chosen wd).five = 19 ∨
    (chosen wd).five = 30 ∨ (chosen wd).five = 31

theorem fields {wd : ℕ} (h : wd &&& 2047 ≤ 1492) : Fields wd := by
  have e := List.all_eq_true.mp whole (wd &&& 2047) (List.mem_range.mpr (Nat.lt_succ_of_le h))
  simp only [checkEntry,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,g⟩,j⟩,k⟩ := e
  exact ⟨a,b,c,d,f,g,j,by unfold chosen; tauto⟩

theorem chosen_certified (wd : ℕ) : Certified (chosen wd) := table_certified _

end Octahedral.Grid
