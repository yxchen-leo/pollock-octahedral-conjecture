import RegularTable
import SplitTransfer

/-!
Residue-dependent transfers in both directions. The last four certificates
are restricted to the residue classes indicated in their statements.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace Octahedral.Split
open Transfer

def bs_1_1_9 : List Branch :=
  [⟨true, (1,1,1), ⟨1,3,3,3,6,
      ((0,0,3),(0,1,0),(1,0,0)),
      [((0,0,3),(0,3,0),(1,0,0)),
       ((0,0,3),(3,0,0),(0,1,0)),
       ((0,3,0),(3,0,0),(0,0,1))]⟩⟩,
   ⟨false, (1,1,1), ⟨9,3,3,3,1,
      ((0,0,3),(0,3,0),(1,0,0)),
      [((0,0,3),(0,1,0),(1,0,0))]⟩⟩]

theorem row_1_1_9 : Regular (1,1,9) :=
  all_plan 3 3 bs_1_1_9
    ⟨reg_1_1_1, reg_1_1_1, trivial⟩ (by unfold checkPlan; decide +kernel)

def bs_1_9_9 : List Branch :=
  [⟨false, (1,1,1), ⟨9,3,3,3,1,
      ((0,0,3),(0,1,0),(1,0,0)),
      [((0,0,3),(0,3,0),(1,0,0))]⟩⟩,
   ⟨true, (1,1,1), ⟨1,3,3,3,2,
      ((0,0,3),(0,3,0),(1,0,0)),
      [((0,0,3),(0,1,0),(1,0,0)),
       ((0,3,0),(0,0,1),(1,0,0)),
       ((3,0,0),(0,0,1),(0,1,0))]⟩⟩]

theorem row_1_9_9 : Regular (1,9,9) :=
  all_plan 3 3 bs_1_9_9
    ⟨reg_1_1_1, reg_1_1_1, trivial⟩ (by unfold checkPlan; decide +kernel)

def bs_2_6_9 : List Branch :=
  [⟨true, (1,2,6), ⟨1,3,3,3,4,
      ((0,0,3),(1,0,0),(0,1,0)),
      [((0,3,0),(0,0,3),(1,0,0))]⟩⟩,
   ⟨false, (2,3,6), ⟨3,3,3,3,1,
      ((0,0,3),(1,0,0),(0,1,0)),
      [((0,3,0),(0,0,3),(1,0,0))]⟩⟩]

theorem row_2_6_9 : Regular (2,6,9) :=
  all_plan 3 3 bs_2_6_9
    ⟨reg_1_2_6, reg_2_3_6, trivial⟩ (by unfold checkPlan; decide +kernel)

def bs_1_6_18 : List Branch :=
  [⟨true, (1,2,6), ⟨1,3,3,3,2,
      ((1,0,0),(0,0,3),(0,1,0)),
      [((3,0,0),(0,0,3),(0,1,0))]⟩⟩,
   ⟨false, (2,3,6), ⟨3,3,3,3,1,
      ((0,3,0),(1,0,0),(0,0,1)),
      [((0,3,0),(1,0,0),(0,0,3))]⟩⟩]

theorem row_1_6_18 : Regular (1,6,18) :=
  all_plan 3 3 bs_1_6_18
    ⟨reg_1_2_6, reg_2_3_6, trivial⟩ (by unfold checkPlan; decide +kernel)

def bs_1_24_72 : List Branch :=
  [⟨true, (1,8,24), ⟨1,3,3,3,2,
      ((1,0,0),(0,0,3),(0,1,0)),
      [((3,0,0),(0,0,3),(0,1,0))]⟩⟩,
   ⟨false, (3,8,24), ⟨3,3,3,3,1,
      ((3,0,0),(0,1,0),(0,0,1)),
      [((1,0,0),(0,3,0),(0,0,3))]⟩⟩]

theorem row_1_24_72 : Regular (1,24,72) :=
  all_plan 3 3 bs_1_24_72
    ⟨reg_1_8_24, reg_3_8_24, trivial⟩ (by unfold checkPlan; decide +kernel)

def bs_8_9_24 : List Branch :=
  [⟨true, (1,8,24), ⟨1,3,3,3,4,
      ((0,3,0),(1,0,0),(0,0,1)),
      [((0,3,0),(1,0,0),(0,0,3))]⟩⟩,
   ⟨false, (3,8,24), ⟨3,3,3,3,1,
      ((0,0,3),(1,0,0),(0,1,0)),
      [((0,3,0),(0,0,3),(1,0,0))]⟩⟩]

theorem row_8_9_24 : Regular (8,9,24) :=
  all_plan 3 3 bs_8_9_24
    ⟨reg_1_8_24, reg_3_8_24, trivial⟩ (by unfold checkPlan; decide +kernel)

def bs_1_5_25 : List Branch :=
  [⟨true, (1,1,5), ⟨1,5,5,5,18,
      ((0,0,5),(1,0,0),(0,1,0)),
      [((0,5,0),(0,0,5),(1,0,0)),
       ((5,0,0),(0,0,5),(0,1,0))]⟩⟩,
   ⟨false, (1,5,5), ⟨5,5,5,5,1,
      ((0,0,5),(1,0,0),(0,1,0)),
      [((0,5,0),(0,0,5),(1,0,0))]⟩⟩]

theorem row_1_5_25 : Regular (1,5,25) :=
  all_plan 5 5 bs_1_5_25
    ⟨reg_1_1_5, reg_1_5_5, trivial⟩ (by unfold checkPlan; decide +kernel)

def bs_1_3_18 : List Branch :=
  [⟨true, (1,2,3), ⟨1,3,3,3,2,
      ((1,0,0),(0,0,3),(0,1,0)),
      [((3,0,0),(0,0,3),(0,1,0))]⟩⟩,
   ⟨false, (1,3,6), ⟨3,3,3,3,1,
      ((0,3,0),(1,0,0),(0,0,1)),
      [((0,3,0),(1,0,0),(0,0,3))]⟩⟩]

theorem row_1_3_18 : Regular (1,3,18) :=
  all_plan 3 3 bs_1_3_18
    ⟨reg_1_2_3, reg_1_3_6, trivial⟩ (by unfold checkPlan; decide +kernel)

def bs_2_3_9 : List Branch :=
  [⟨true, (1,2,3), ⟨1,3,3,3,4,
      ((0,0,3),(1,0,0),(0,1,0)),
      [((0,3,0),(0,0,3),(1,0,0))]⟩⟩,
   ⟨false, (1,3,6), ⟨3,3,3,3,1,
      ((0,0,3),(1,0,0),(0,1,0)),
      [((0,3,0),(0,0,3),(1,0,0))]⟩⟩]

theorem row_2_3_9 : Regular (2,3,9) :=
  all_plan 3 3 bs_2_3_9
    ⟨reg_1_2_3, reg_1_3_6, trivial⟩ (by unfold checkPlan; decide +kernel)

def bs_1_4_36 : List Branch :=
  [⟨true, (1,1,4), ⟨1,6,12,6,274,
      ((0,0,6),(1,0,0),(0,1,0)),
      [((0,6,0),(0,0,6),(1,0,0)),
       ((6,0,0),(0,0,6),(0,1,0)),
       ((6,0,0),(0,3,0),(0,0,2)),
       ((0,6,0),(3,0,0),(0,0,2))]⟩⟩,
   ⟨false, (1,4,4), ⟨9,3,3,3,1,
      ((3,0,0),(0,0,3),(0,1,0)),
      [((1,0,0),(0,0,3),(0,1,0))]⟩⟩]

theorem other_1_4_36 {n : ℕ} (loc : Local (1,4,36) n) (h : n%12 ≠ 5) :
    Represented (1,4,36) n :=
  plan 12 6 bs_1_4_36 (fun r => decide (r%12 ≠ 5))
    ⟨reg_1_1_4, reg_1_4_4, trivial⟩ (by unfold checkPlan; decide +kernel)
    loc (by simp only [decide_eq_true_eq]; simpa using h)

def bs_1_1_16 : List Branch :=
  [⟨false, (1,1,8), ⟨2,2,2,2,1,
      ((1,1,0),(-1,1,0),(0,0,1)),
      [((1,-1,0),(1,1,0),(0,0,2))]⟩⟩,
   ⟨true, (1,1,1), ⟨1,4,8,4,37,
      ((0,0,4),(0,1,0),(1,0,0)),
      [((0,0,4),(0,4,0),(1,0,0)),
       ((0,0,4),(4,0,0),(0,1,0)),
       ((0,4,0),(4,0,0),(0,0,1))]⟩⟩]

theorem other_1_1_16 {n : ℕ} (loc : Local (1,1,16) n) (h : n%8 ≠ 1) :
    Represented (1,1,16) n :=
  plan 8 4 bs_1_1_16 (fun r => decide (r%8 ≠ 1))
    ⟨reg_1_1_8, reg_1_1_1, trivial⟩ (by unfold checkPlan; decide +kernel)
    loc (by simp only [decide_eq_true_eq]; simpa using h)

def bs_1_2_32 : List Branch :=
  [⟨false, (1,2,16), ⟨2,2,2,2,1,
      ((0,2,0),(1,0,0),(0,0,1)),
      [((0,2,0),(1,0,0),(0,0,2))]⟩⟩,
   ⟨true, (1,1,1), ⟨1,8,8,8,9,
      ((0,1,4),(0,-1,4),(1,0,0)),
      [((0,0,8),(4,-4,0),(1,1,0)),
       ((0,8,0),(4,0,-4),(1,0,1)),
       ((8,0,0),(0,4,4),(0,1,-1)),
       ((8,0,0),(0,4,-4),(0,1,1)),
       ((0,0,8),(4,4,0),(1,-1,0)),
       ((0,8,0),(4,0,4),(1,0,-1))]⟩⟩]

theorem other_1_2_32 {n : ℕ} (loc : Local (1,2,32) n) (h : n%8 ≠ 1) :
    Represented (1,2,32) n :=
  plan 8 4 bs_1_2_32 (fun r => decide (r%8 ≠ 1))
    ⟨reg_1_2_16, reg_1_1_1, trivial⟩ (by unfold checkPlan; decide +kernel)
    loc (by simp only [decide_eq_true_eq]; simpa using h)

def bs_1_8_64 : List Branch :=
  [⟨false, (1,2,16), ⟨4,2,2,2,1,
      ((2,0,0),(0,1,0),(0,0,1)),
      [((1,0,0),(0,2,0),(0,0,2))]⟩⟩]

theorem other_1_8_64 {n : ℕ} (loc : Local (1,8,64) n) (h : n%8 ≠ 1) :
    Represented (1,8,64) n :=
  plan 8 4 bs_1_8_64 (fun r => decide (r%8 ≠ 1))
    ⟨reg_1_2_16, trivial⟩ (by unfold checkPlan; decide +kernel)
    loc (by simp only [decide_eq_true_eq]; simpa using h)

end Octahedral.Split
