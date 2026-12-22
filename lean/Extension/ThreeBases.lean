import FormsThree
import Form436

/-!
Reduction of the entire Jones–Pall input for the Pollock problem to
three small forms. Reverse maps can have denominators larger than the
inverse of the given embedding. Their identities and use on every
relevant congruence class are checked separately.
-/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
namespace Octahedral.Split
open Transfer

def bs_1_1_6 : List Branch :=
  [⟨true, (1,1,3), ⟨2,2,4,2,4,
      ((1,1,0),(-1,1,0),(0,0,2)),
      [((1,-1,0),(1,1,0),(0,0,1))]⟩⟩,
   ⟨false, (1,1,3), ⟨2,2,2,2,1,
      ((1,1,0),(-1,1,0),(0,0,1)),
      [((1,-1,0),(1,1,0),(0,0,2))]⟩⟩]

theorem via_1_1_6 (reg : Regular (1,1,3)) : Regular (1,1,6) :=
  all_plan 4 2 bs_1_1_6
    ⟨reg, reg, trivial⟩ (by unfold checkPlan; decide +kernel)

theorem via_1_1_24 (reg : Regular (1,1,6)) : Regular (1,1,24) :=
  Transfer.transfer (g:=(1,1,6)) ⟨1,8,16,8,14135,
    ((0,1,0),(1,0,0),(0,0,2)),
    [((0,-8,0),(8,0,0),(0,0,-4)),
     ((2,-6,-12),(-6,2,-12),(-1,-1,2)),
     ((2,-6,12),(-6,2,12),(-1,-1,-2)),
     ((2,6,-12),(-6,-2,-12),(-1,1,2)),
     ((2,6,12),(-6,-2,12),(-1,1,-2))]⟩
    (by decide +kernel) reg

theorem via_1_4_6 (reg : Regular (1,1,6)) : Regular (1,4,6) :=
  Transfer.transfer (g:=(1,1,6)) ⟨1,8,16,8,65531,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,-8,0),(4,0,0),(0,0,-8)),
     ((2,-6,-12),(-3,1,-6),(-2,-2,4)),
     ((2,-6,12),(-3,1,6),(-2,-2,-4)),
     ((2,6,-12),(-3,-1,-6),(-2,2,4)),
     ((2,6,12),(-3,-1,6),(-2,2,-4)),
     ((8,0,0),(0,-4,0),(0,0,-8))]⟩
    (by decide +kernel) reg

def bs_1_6_16 : List Branch :=
  [⟨true, (1,4,6), ⟨1,8,16,8,38610,
      ((1,0,0),(0,0,2),(0,1,0)),
      [((0,-16,0),(0,0,-8),(2,0,0)),
       ((8,0,0),(0,0,-8),(0,-4,0))]⟩⟩,
   ⟨false, (1,4,6), ⟨4,2,4,2,1,
      ((2,0,0),(0,0,2),(0,1,0)),
      [((1,0,0),(0,0,2),(0,1,0))]⟩⟩]

theorem via_1_6_16 (reg : Regular (1,4,6)) : Regular (1,6,16) :=
  all_plan 16 8 bs_1_6_16
    ⟨reg, reg, trivial⟩ (by unfold checkPlan; decide +kernel)

theorem via_1_5_10 (reg : Regular (1,2,5)) : Regular (1,5,10) :=
  Transfer.transfer (g:=(1,2,5)) ⟨5,5,5,5,1,
    ((0,5,0),(0,0,5),(1,0,0)),
    [((0,0,5),(1,0,0),(0,1,0))]⟩
    (by decide +kernel) reg

theorem via_1_5_40 (reg : Regular (1,5,10)) : Regular (1,5,40) :=
  Transfer.transfer (g:=(1,5,10)) ⟨1,8,16,8,29555,
    ((1,0,0),(0,1,0),(0,0,2)),
    [((2,-10,-20),(-2,-6,4),(-1,1,-2)),
     ((2,-10,20),(-2,-6,-4),(-1,1,2)),
     ((2,10,-20),(-2,6,4),(-1,-1,-2)),
     ((2,10,20),(-2,6,-4),(-1,-1,2)),
     ((8,0,0),(0,-8,0),(0,0,-4))]⟩
    (by decide +kernel) reg

theorem via_2_5_10 (reg : Regular (1,5,10)) : Regular (2,5,10) :=
  Transfer.transfer (g:=(1,5,10)) ⟨2,8,16,8,21781,
    ((2,0,0),(0,0,2),(0,1,0)),
    [((1,-5,-10),(-2,2,-4),(-1,-3,2)),
     ((1,-5,10),(-2,2,4),(-1,-3,-2)),
     ((1,5,-10),(-2,-2,-4),(-1,3,2)),
     ((1,5,10),(-2,-2,4),(-1,3,-2)),
     ((4,0,0),(0,0,-8),(0,-4,0))]⟩
    (by decide +kernel) reg

def bs_5_8_40 : List Branch :=
  [⟨true, (2,5,10), ⟨1,4,8,4,32,
      ((0,2,0),(1,0,0),(0,0,2)),
      [((0,-4,0),(2,0,0),(0,0,-2))]⟩⟩,
   ⟨false, (2,5,10), ⟨4,2,2,2,1,
      ((0,2,0),(1,0,0),(0,0,1)),
      [((0,2,0),(1,0,0),(0,0,2))]⟩⟩]

theorem via_5_8_40 (reg : Regular (2,5,10)) : Regular (5,8,40) :=
  all_plan 8 4 bs_5_8_40
    ⟨reg, reg, trivial⟩ (by unfold checkPlan; decide +kernel)

theorem via_2_5_15 (reg : Regular (1,3,10)) : Regular (2,5,15) :=
  Transfer.transfer (g:=(1,3,10)) ⟨5,5,5,5,1,
    ((0,5,0),(0,0,5),(1,0,0)),
    [((0,0,5),(1,0,0),(0,1,0))]⟩
    (by decide +kernel) reg

theorem via_1_10_30 (reg : Regular (2,5,15)) : Regular (1,10,30) :=
  Transfer.transfer (g:=(2,5,15)) ⟨2,4,8,4,85,
    ((1,0,0),(0,1,3),(0,-1,1)),
    [((4,0,0),(0,-2,0),(0,0,-2)),
     ((4,0,0),(0,-1,-3),(0,1,-1)),
     ((4,0,0),(0,-1,3),(0,1,1))]⟩
    (by decide +kernel) reg

theorem via_1_40_120 (reg : Regular (1,10,30)) : Regular (1,40,120) :=
  Transfer.transfer (g:=(1,10,30)) ⟨1,4,8,4,19,
    ((1,0,0),(0,1,3),(0,-1,1)),
    [((4,0,0),(0,-2,0),(0,0,-2)),
     ((4,0,0),(0,-1,-3),(0,1,-1)),
     ((4,0,0),(0,-1,3),(0,1,1))]⟩
    (by decide +kernel) reg


def Bases : Prop := Regular (1,1,3) ∧ Regular (1,2,5) ∧ Regular (1,3,10)

private theorem prepend {f : Triple} {xs : List Triple} (h : Regular f)
    (r : ∀ t ∈ xs, Regular t) : ∀ t ∈ f :: xs, Regular t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact h
  · exact r t ht

theorem remaining_of_bases (h : Bases) : Transfer.Remaining := by
  obtain ⟨h3,h5,h30⟩ := h
  have r6 := via_1_1_6 h3
  have r36 := from113_1_3_36 h3
  have r10 := via_1_5_10 h5
  refine prepend (via_1_6_16 (via_1_4_6 r6)) ?_
  refine prepend (via_1_40_120 (via_1_10_30 (via_2_5_15 h30))) ?_
  refine prepend (via_1_1_24 r6) ?_
  refine prepend (via_5_8_40 (via_2_5_10 r10)) ?_
  refine prepend row_1_1_16 ?_
  refine prepend r36 ?_
  refine prepend row_1_4_36 ?_
  refine prepend row_1_24_72 ?_
  refine prepend row_8_9_24 ?_
  refine prepend (from336_1_48_144 r36) ?_
  refine prepend row_1_2_32 ?_
  refine prepend (via_1_5_40 r10) ?_
  refine prepend row_1_5_25 ?_
  refine prepend row_1_8_64 ?_
  simp

theorem jonesPall_of_bases (h : Bases) : JonesPall :=
  jonesPall_iff.mpr (remaining_of_bases h)

end Octahedral.Split
