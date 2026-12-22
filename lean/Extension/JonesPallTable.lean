import SevenRegular
import JonesPallProof

/-!
The manuscript only needs the 95 entries of RegularTransfer.listed.
For the remaining seven rows of Jones and Pall, Table I, use the
extra base (1,1,21) and elementary integral transfers.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace Octahedral.Seven

open Transfer

theorem regular_3_3_7 : Regular (3,3,7) :=
  Transfer.transfer (g:=(1,1,21)) ⟨3,3,3,3,1,
    ((3,0,0),(0,3,0),(0,0,1)),
    [((1,0,0),(0,1,0),(0,0,3))]⟩
    (by decide +kernel) regular_1_1_21

theorem regular_3_7_7 : Regular (3,7,7) :=
  Transfer.transfer (g:=(1,1,21)) ⟨7,7,7,7,1,
    ((0,7,0),(0,0,7),(1,0,0)),
    [((0,0,7),(1,0,0),(0,1,0))]⟩
    (by decide +kernel) regular_1_1_21

theorem regular_1_21_21 : Regular (1,21,21) :=
  Transfer.transfer (g:=(3,7,7)) ⟨3,3,3,3,1,
    ((1,0,0),(0,3,0),(0,0,3)),
    [((3,0,0),(0,1,0),(0,0,1))]⟩
    (by decide +kernel) regular_3_7_7

theorem regular_1_9_21 : Regular (1,9,21) :=
  Transfer.transfer (g:=(1,1,21)) ⟨1,3,3,3,3,
    ((1,0,0),(0,3,0),(0,0,1)),
    [((3,0,0),(0,1,0),(0,0,3)),((0,3,0),(1,0,0),(0,0,3))]⟩
    (by decide +kernel) regular_1_1_21

theorem regular_3_7_63 : Regular (3,7,63) :=
  Transfer.transfer (g:=(3,7,7)) ⟨1,3,3,3,3,
    ((1,0,0),(0,1,0),(0,0,3)),
    [((3,0,0),(0,3,0),(0,0,1)),((3,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) regular_3_7_7

theorem regular_1_12_36 : Regular (1,12,36) :=
  Transfer.transfer (g:=(1,3,36)) ⟨1,4,4,4,3,
    ((1,0,0),(0,2,0),(0,0,1)),
    [((4,0,0),(0,2,0),(0,0,4)),
     ((2,6,0),(1,-1,0),(0,0,4)),((2,-6,0),(1,1,0),(0,0,4))]⟩
    (by decide +kernel) Mordell.regular_1_3_36

def unused : List Triple := [(1,1,21),(1,9,21),(1,12,36),(1,21,21),(3,3,7),(3,7,7),(3,7,63)]
def tableI : List Triple := listed ++ unused

theorem inventory :
    listed.length = 95 ∧ tableI.length = 102 ∧ tableI.Nodup ∧
    tableI.all (fun f => decide (0 < f.1 ∧ f.1 ≤ f.2.1 ∧ f.2.1 ≤ f.2.2)) := by
  decide +kernel

theorem tableI_regular : ∀ f ∈ tableI, Regular f := by
  intro f m
  rcases List.mem_append.mp m with h|h
  · exact Mordell.all_forms f h
  simp only [unused,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact regular_1_1_21
  · exact regular_1_9_21
  · exact regular_1_12_36
  · exact regular_1_21_21
  · exact regular_3_3_7
  · exact regular_3_7_7
  · exact regular_3_7_63

end Octahedral.Seven
