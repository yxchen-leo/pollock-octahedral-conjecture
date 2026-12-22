import ThreeRegular
import LatticeTransfer

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-!
Each step contains the multiplier, denominator, modulus, period, mask,
forward matrix and all reverse matrices. Each tuple is checked by the
kernel before the transfer theorem can be used. Matrices are row-major.
-/
namespace Octahedral.Transfer

theorem reg_1_1_1 : Regular (1,1,1) := three_regular

theorem reg_1_1_4 : Regular (1,1,4) :=
  transfer (g := (1,1,1)) ⟨1,2,4,2,7,
    ((0,0,2),(1,0,0),(0,1,0)),
    [((0,2,0),(0,0,2),(1,0,0)),
     ((2,0,0),(0,0,2),(0,1,0)),
     ((2,0,0),(0,2,0),(0,0,1))]⟩
    (by decide +kernel) reg_1_1_1

theorem reg_1_1_2 : Regular (1,1,2) :=
  transfer (g := (1,1,4)) ⟨2,2,2,2,1,
    ((1,1,0),(1,-1,0),(0,0,1)),
    [((1,1,0),(1,-1,0),(0,0,2))]⟩
    (by decide +kernel) reg_1_1_4

theorem reg_1_4_4 : Regular (1,4,4) :=
  transfer (g := (1,1,4)) ⟨1,2,4,2,3,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2)),
     ((2,0,0),(0,1,0),(0,0,2))]⟩
    (by decide +kernel) reg_1_1_4

theorem reg_1_2_2 : Regular (1,2,2) :=
  transfer (g := (1,1,1)) ⟨1,2,2,2,3,
    ((0,1,1),(0,1,-1),(1,0,0)),
    [((0,0,2),(1,1,0),(1,-1,0)),
     ((0,2,0),(1,0,1),(1,0,-1)),
     ((2,0,0),(0,1,1),(0,1,-1))]⟩
    (by decide +kernel) reg_1_1_1

theorem reg_1_3_6 : Regular (1,3,6) :=
  transfer (g := (1,1,2)) ⟨1,3,3,3,3,
    ((0,1,2),(1,0,0),(0,-1,1)),
    [((0,3,0),(1,0,-2),(1,0,1)),
     ((3,0,0),(0,1,2),(0,1,-1)),
     ((3,0,0),(0,1,-2),(0,1,1)),
     ((0,3,0),(1,0,2),(1,0,-1))]⟩
    (by decide +kernel) reg_1_1_2

theorem reg_1_2_3 : Regular (1,2,3) :=
  transfer (g := (1,3,6)) ⟨3,3,3,3,1,
    ((0,0,3),(1,0,0),(0,1,0)),
    [((0,3,0),(0,0,3),(1,0,0))]⟩
    (by decide +kernel) reg_1_3_6

theorem reg_2_3_6 : Regular (2,3,6) :=
  transfer (g := (1,2,2)) ⟨1,3,3,3,5,
    ((0,1,2),(0,-1,1),(1,0,0)),
    [((0,0,3),(1,-2,0),(1,1,0)),
     ((0,3,0),(1,0,-2),(1,0,1)),
     ((0,3,0),(1,0,2),(1,0,-1)),
     ((0,0,3),(1,2,0),(1,-1,0))]⟩
    (by decide +kernel) reg_1_2_2

theorem reg_1_2_6 : Regular (1,2,6) :=
  transfer (g := (2,3,6)) ⟨3,3,3,3,1,
    ((0,0,3),(1,0,0),(0,1,0)),
    [((0,3,0),(0,0,3),(1,0,0))]⟩
    (by decide +kernel) reg_2_3_6

theorem reg_1_8_8 : Regular (1,8,8) :=
  transfer (g := (1,1,1)) ⟨1,4,8,4,19,
    ((0,2,2),(0,2,-2),(1,0,0)),
    [((0,0,4),(1,1,0),(1,-1,0)),
     ((0,4,0),(1,0,1),(1,0,-1)),
     ((4,0,0),(0,1,1),(0,1,-1))]⟩
    (by decide +kernel) reg_1_1_1

theorem reg_1_2_8 : Regular (1,2,8) :=
  transfer (g := (1,1,1)) ⟨1,4,8,4,95,
    ((0,1,2),(0,-1,2),(1,0,0)),
    [((0,0,4),(2,-2,0),(1,1,0)),
     ((0,4,0),(2,0,-2),(1,0,1)),
     ((4,0,0),(0,2,2),(0,1,-1)),
     ((4,0,0),(0,2,-2),(0,1,1)),
     ((0,4,0),(2,0,2),(1,0,-1)),
     ((0,0,4),(2,2,0),(1,-1,0))]⟩
    (by decide +kernel) reg_1_1_1

theorem reg_1_2_4 : Regular (1,2,4) :=
  transfer (g := (1,2,8)) ⟨2,2,2,2,1,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2))]⟩
    (by decide +kernel) reg_1_2_8

theorem reg_1_4_8 : Regular (1,4,8) :=
  transfer (g := (1,2,4)) ⟨1,2,4,2,3,
    ((1,0,0),(0,0,2),(0,1,0)),
    [((2,0,0),(0,0,2),(0,1,0))]⟩
    (by decide +kernel) reg_1_2_4

theorem reg_1_5_5 : Regular (1,5,5) :=
  transfer (g := (1,1,1)) ⟨1,5,5,5,19,
    ((0,2,1),(0,1,-2),(1,0,0)),
    [((0,0,5),(2,1,0),(1,-2,0)),
     ((0,5,0),(2,0,1),(1,0,-2)),
     ((5,0,0),(0,2,-1),(0,1,2)),
     ((5,0,0),(0,2,1),(0,1,-2)),
     ((0,5,0),(2,0,-1),(1,0,2)),
     ((0,0,5),(2,-1,0),(1,2,0))]⟩
    (by decide +kernel) reg_1_1_1

theorem reg_1_1_5 : Regular (1,1,5) :=
  transfer (g := (1,5,5)) ⟨5,5,5,5,1,
    ((0,0,5),(1,0,0),(0,1,0)),
    [((0,5,0),(0,0,5),(1,0,0))]⟩
    (by decide +kernel) reg_1_5_5

theorem reg_1_1_8 : Regular (1,1,8) :=
  transfer (g := (1,1,1)) ⟨2,4,16,8,1301,
    ((0,0,4),(1,1,0),(1,-1,0)),
    [((0,2,2),(0,2,-2),(1,0,0)),
     ((2,0,2),(2,0,-2),(0,1,0)),
     ((2,2,0),(2,-2,0),(0,0,1))]⟩
    (by decide +kernel) reg_1_1_1

theorem reg_3_8_24 : Regular (3,8,24) :=
  transfer (g := (1,1,1)) ⟨1,12,12,12,2313,
    ((1,0,4),(-1,2,2),(-1,-2,2)),
    [((4,-4,-4),(0,3,-3),(2,1,1)),
     ((4,-4,-4),(3,3,0),(1,-1,2)),
     ((4,-4,4),(0,3,3),(2,1,-1)),
     ((4,-4,-4),(3,0,3),(1,2,-1)),
     ((4,-4,4),(3,0,-3),(1,2,1)),
     ((4,-4,4),(3,3,0),(1,-1,-2)),
     ((4,4,4),(0,3,-3),(2,-1,-1)),
     ((4,4,-4),(3,-3,0),(1,1,2)),
     ((4,4,4),(3,-3,0),(1,1,-2)),
     ((4,4,-4),(0,3,3),(2,-1,1)),
     ((4,4,4),(3,0,-3),(1,-2,1)),
     ((4,4,-4),(3,0,3),(1,-2,-1))]⟩
    (by decide +kernel) reg_1_1_1

theorem reg_1_8_24 : Regular (1,8,24) :=
  transfer (g := (3,8,24)) ⟨3,3,3,3,1,
    ((1,0,0),(0,0,3),(0,1,0)),
    [((3,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) reg_3_8_24

theorem reg_1_2_16 : Regular (1,2,16) :=
  transfer (g := (1,1,1)) ⟨2,8,32,16,21303637,
    ((0,2,0),(1,0,4),(-1,0,4)),
    [((0,4,-4),(4,0,0),(0,1,1)),
     ((4,-4,0),(0,0,4),(1,1,0)),
     ((0,4,4),(4,0,0),(0,1,-1)),
     ((4,0,-4),(0,4,0),(1,0,1)),
     ((4,0,4),(0,4,0),(1,0,-1)),
     ((4,4,0),(0,0,4),(1,-1,0))]⟩
    (by decide +kernel) reg_1_1_1

theorem reg_1_8_16 : Regular (1,8,16) :=
  transfer (g := (1,2,16)) ⟨1,2,4,2,3,
    ((1,0,0),(0,2,0),(0,0,1)),
    [((2,0,0),(0,1,0),(0,0,2))]⟩
    (by decide +kernel) reg_1_2_16

theorem reg_1_16_24 (h : Regular (1,6,16)) : Regular (1,16,24) :=
  transfer (g := (1,6,16)) ⟨1,2,4,2,3,
    ((1,0,0),(0,0,2),(0,1,0)),
    [((2,0,0),(0,0,2),(0,1,0))]⟩
    (by decide +kernel) h

theorem reg_2_3_8 (h : Regular (1,6,16)) : Regular (2,3,8) :=
  transfer (g := (1,6,16)) ⟨2,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) h

theorem reg_3_8_8 (h : Regular (1,6,16)) : Regular (3,8,8) :=
  transfer (g := (2,3,8)) ⟨1,2,4,2,9,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2))]⟩
    (by decide +kernel) (reg_2_3_8 h)

theorem reg_1_4_6 (h : Regular (1,6,16)) : Regular (1,4,6) :=
  transfer (g := (2,3,8)) ⟨2,2,2,2,1,
    ((1,0,0),(0,0,2),(0,1,0)),
    [((2,0,0),(0,0,2),(0,1,0))]⟩
    (by decide +kernel) (reg_2_3_8 h)

theorem reg_1_4_24 (h : Regular (1,6,16)) : Regular (1,4,24) :=
  transfer (g := (1,4,6)) ⟨1,2,4,2,3,
    ((1,0,0),(0,1,0),(0,0,2)),
    [((2,0,0),(0,2,0),(0,0,1))]⟩
    (by decide +kernel) (reg_1_4_6 h)

theorem reg_2_2_3 (h : Regular (1,6,16)) : Regular (2,2,3) :=
  transfer (g := (1,4,6)) ⟨2,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_4_6 h)

theorem reg_3_4_4 (h : Regular (1,6,16)) : Regular (3,4,4) :=
  transfer (g := (2,2,3)) ⟨1,2,4,2,9,
    ((0,1,1),(0,1,-1),(1,0,0)),
    [((0,0,2),(1,1,0),(1,-1,0))]⟩
    (by decide +kernel) (reg_2_2_3 h)

theorem reg_1_1_6 (h : Regular (1,6,16)) : Regular (1,1,6) :=
  transfer (g := (2,2,3)) ⟨2,2,2,2,1,
    ((1,0,0),(0,1,0),(0,0,2)),
    [((2,0,0),(0,2,0),(0,0,1))]⟩
    (by decide +kernel) (reg_2_2_3 h)

theorem reg_1_1_3 (h : Regular (1,6,16)) : Regular (1,1,3) :=
  transfer (g := (1,1,6)) ⟨2,2,2,2,1,
    ((1,1,0),(1,-1,0),(0,0,1)),
    [((1,1,0),(1,-1,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_1_6 h)

theorem reg_1_3_3 (h : Regular (1,6,16)) : Regular (1,3,3) :=
  transfer (g := (1,1,3)) ⟨3,3,3,3,1,
    ((0,3,0),(0,0,3),(1,0,0)),
    [((0,0,3),(1,0,0),(0,1,0))]⟩
    (by decide +kernel) (reg_1_1_3 h)

theorem reg_1_6_6 (h : Regular (1,6,16)) : Regular (1,6,6) :=
  transfer (g := (2,2,3)) ⟨3,3,3,3,1,
    ((0,3,0),(0,0,3),(1,0,0)),
    [((0,0,3),(1,0,0),(0,1,0))]⟩
    (by decide +kernel) (reg_2_2_3 h)

theorem reg_1_12_12 (h : Regular (1,6,16)) : Regular (1,12,12) :=
  transfer (g := (1,6,6)) ⟨1,2,4,2,3,
    ((1,0,0),(0,1,1),(0,1,-1)),
    [((2,0,0),(0,1,1),(0,1,-1))]⟩
    (by decide +kernel) (reg_1_6_6 h)

theorem reg_2_3_3 (h : Regular (1,6,16)) : Regular (2,3,3) :=
  transfer (g := (1,6,6)) ⟨2,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_6_6 h)

theorem reg_1_6_24 (h : Regular (1,6,16)) : Regular (1,6,24) :=
  transfer (g := (2,3,8)) ⟨3,3,3,3,1,
    ((0,3,0),(1,0,0),(0,0,3)),
    [((0,3,0),(1,0,0),(0,0,1))]⟩
    (by decide +kernel) (reg_2_3_8 h)

theorem reg_1_24_24 (h : Regular (1,6,16)) : Regular (1,24,24) :=
  transfer (g := (1,6,24)) ⟨1,2,4,2,3,
    ((1,0,0),(0,2,0),(0,0,1)),
    [((2,0,0),(0,1,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_6_24 h)

theorem reg_2_3_12 (h : Regular (1,6,16)) : Regular (2,3,12) :=
  transfer (g := (1,6,24)) ⟨2,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_6_24 h)

theorem reg_3_8_12 (h : Regular (1,6,16)) : Regular (3,8,12) :=
  transfer (g := (2,3,12)) ⟨1,2,4,2,9,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2))]⟩
    (by decide +kernel) (reg_2_3_12 h)

theorem reg_2_3_48 (h : Regular (1,6,16)) : Regular (2,3,48) :=
  transfer (g := (1,6,16)) ⟨3,3,3,3,1,
    ((0,3,0),(1,0,0),(0,0,3)),
    [((0,3,0),(1,0,0),(0,0,1))]⟩
    (by decide +kernel) h

theorem reg_3_8_48 (h : Regular (1,6,16)) : Regular (3,8,48) :=
  transfer (g := (2,3,48)) ⟨1,2,4,2,9,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2))]⟩
    (by decide +kernel) (reg_2_3_48 h)

theorem reg_1_3_9 (h : Regular (1,6,16)) : Regular (1,3,9) :=
  transfer (g := (1,1,3)) ⟨1,3,3,3,3,
    ((0,0,3),(1,0,0),(0,1,0)),
    [((0,3,0),(0,0,3),(1,0,0)),
     ((3,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) (reg_1_1_3 h)

theorem reg_1_6_9 (h : Regular (1,6,16)) : Regular (1,6,9) :=
  transfer (g := (1,1,6)) ⟨1,3,3,3,3,
    ((0,0,3),(1,0,0),(0,1,0)),
    [((0,3,0),(0,0,3),(1,0,0)),
     ((3,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) (reg_1_1_6 h)

theorem reg_2_3_18 (h : Regular (1,6,16)) : Regular (2,3,18) :=
  transfer (g := (2,2,3)) ⟨1,3,3,3,5,
    ((0,0,3),(1,0,0),(0,1,0)),
    [((0,3,0),(0,0,3),(1,0,0)),
     ((3,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) (reg_2_2_3 h)

theorem reg_3_4_36 (h : Regular (1,6,16)) : Regular (3,4,36) :=
  transfer (g := (3,4,4)) ⟨1,3,3,3,3,
    ((1,0,0),(0,0,3),(0,1,0)),
    [((3,0,0),(0,0,3),(0,1,0)),
     ((3,0,0),(0,3,0),(0,0,1))]⟩
    (by decide +kernel) (reg_3_4_4 h)

theorem reg_3_8_72 (h : Regular (1,6,16)) : Regular (3,8,72) :=
  transfer (g := (3,8,8)) ⟨1,3,3,3,5,
    ((1,0,0),(0,0,3),(0,1,0)),
    [((3,0,0),(0,0,3),(0,1,0)),
     ((3,0,0),(0,3,0),(0,0,1))]⟩
    (by decide +kernel) (reg_3_8_8 h)

theorem reg_1_10_30 (h : Regular (1,40,120)) : Regular (1,10,30) :=
  transfer (g := (1,40,120)) ⟨4,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) h

theorem reg_2_5_15 (h : Regular (1,40,120)) : Regular (2,5,15) :=
  transfer (g := (1,10,30)) ⟨2,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_10_30 h)

theorem reg_3_10_30 (h : Regular (1,40,120)) : Regular (3,10,30) :=
  transfer (g := (1,10,30)) ⟨3,3,3,3,1,
    ((3,0,0),(0,0,3),(0,1,0)),
    [((1,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) (reg_1_10_30 h)

theorem reg_5_6_15 (h : Regular (1,40,120)) : Regular (5,6,15) :=
  transfer (g := (3,10,30)) ⟨2,2,2,2,1,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2))]⟩
    (by decide +kernel) (reg_3_10_30 h)

theorem reg_3_40_120 (h : Regular (1,40,120)) : Regular (3,40,120) :=
  transfer (g := (1,40,120)) ⟨3,3,3,3,1,
    ((3,0,0),(0,0,3),(0,1,0)),
    [((1,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) h

theorem reg_1_3_10 (h : Regular (1,40,120)) : Regular (1,3,10) :=
  transfer (g := (2,5,15)) ⟨5,5,5,5,1,
    ((0,0,5),(1,0,0),(0,1,0)),
    [((0,5,0),(0,0,5),(1,0,0))]⟩
    (by decide +kernel) (reg_2_5_15 h)

theorem reg_1_3_30 (h : Regular (1,40,120)) : Regular (1,3,30) :=
  transfer (g := (1,3,10)) ⟨3,3,3,3,1,
    ((0,3,0),(1,0,0),(0,0,3)),
    [((0,3,0),(1,0,0),(0,0,1))]⟩
    (by decide +kernel) (reg_1_3_10 h)

theorem reg_2_5_6 (h : Regular (1,40,120)) : Regular (2,5,6) :=
  transfer (g := (1,10,30)) ⟨5,5,5,5,1,
    ((0,5,0),(1,0,0),(0,0,1)),
    [((0,5,0),(1,0,0),(0,0,5))]⟩
    (by decide +kernel) (reg_1_10_30 h)

theorem reg_2_6_15 (h : Regular (1,40,120)) : Regular (2,6,15) :=
  transfer (g := (2,5,6)) ⟨3,3,3,3,1,
    ((0,3,0),(0,0,3),(1,0,0)),
    [((0,0,3),(1,0,0),(0,1,0))]⟩
    (by decide +kernel) (reg_2_5_6 h)

theorem reg_5_8_24 (h : Regular (1,40,120)) : Regular (5,8,24) :=
  transfer (g := (1,40,120)) ⟨5,5,5,5,1,
    ((5,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,5,0),(0,0,5))]⟩
    (by decide +kernel) h

theorem reg_8_15_24 (h : Regular (1,40,120)) : Regular (8,15,24) :=
  transfer (g := (5,8,24)) ⟨3,3,3,3,1,
    ((0,3,0),(0,0,3),(1,0,0)),
    [((0,0,3),(1,0,0),(0,1,0))]⟩
    (by decide +kernel) (reg_5_8_24 h)

theorem reg_1_1_12 (h : Regular (1,1,24)) : Regular (1,1,12) :=
  transfer (g := (1,1,24)) ⟨2,2,2,2,1,
    ((1,1,0),(1,-1,0),(0,0,1)),
    [((1,1,0),(1,-1,0),(0,0,2))]⟩
    (by decide +kernel) h

theorem reg_3_3_4 (h : Regular (1,1,24)) : Regular (3,3,4) :=
  transfer (g := (1,1,12)) ⟨3,3,3,3,1,
    ((3,0,0),(0,3,0),(0,0,1)),
    [((1,0,0),(0,1,0),(0,0,3))]⟩
    (by decide +kernel) (reg_1_1_12 h)

theorem reg_3_3_8 (h : Regular (1,1,24)) : Regular (3,3,8) :=
  transfer (g := (1,1,24)) ⟨3,3,3,3,1,
    ((3,0,0),(0,3,0),(0,0,1)),
    [((1,0,0),(0,1,0),(0,0,3))]⟩
    (by decide +kernel) h

theorem reg_1_4_12 (h : Regular (1,1,24)) : Regular (1,4,12) :=
  transfer (g := (1,1,12)) ⟨1,2,4,2,3,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2)),
     ((2,0,0),(0,1,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_1_12 h)

theorem reg_3_4_12 (h : Regular (1,1,24)) : Regular (3,4,12) :=
  transfer (g := (1,4,12)) ⟨3,3,3,3,1,
    ((3,0,0),(0,0,3),(0,1,0)),
    [((1,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) (reg_1_4_12 h)

theorem reg_1_9_12 (h : Regular (1,1,24)) : Regular (1,9,12) :=
  transfer (g := (1,1,12)) ⟨1,3,3,3,3,
    ((0,3,0),(1,0,0),(0,0,1)),
    [((0,3,0),(1,0,0),(0,0,3)),
     ((3,0,0),(0,1,0),(0,0,3))]⟩
    (by decide +kernel) (reg_1_1_12 h)

theorem reg_1_9_24 (h : Regular (1,1,24)) : Regular (1,9,24) :=
  transfer (g := (1,1,24)) ⟨1,3,3,3,3,
    ((0,3,0),(1,0,0),(0,0,1)),
    [((0,3,0),(1,0,0),(0,0,3)),
     ((3,0,0),(0,1,0),(0,0,3))]⟩
    (by decide +kernel) h

theorem reg_2_5_10 (h : Regular (5,8,40)) : Regular (2,5,10) :=
  transfer (g := (5,8,40)) ⟨4,2,2,2,1,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2))]⟩
    (by decide +kernel) h

theorem reg_1_5_10 (h : Regular (5,8,40)) : Regular (1,5,10) :=
  transfer (g := (2,5,10)) ⟨2,2,2,2,1,
    ((1,0,0),(0,0,2),(0,1,0)),
    [((2,0,0),(0,0,2),(0,1,0))]⟩
    (by decide +kernel) (reg_2_5_10 h)

theorem reg_1_2_5 (h : Regular (5,8,40)) : Regular (1,2,5) :=
  transfer (g := (1,5,10)) ⟨5,5,5,5,1,
    ((0,0,5),(1,0,0),(0,1,0)),
    [((0,5,0),(0,0,5),(1,0,0))]⟩
    (by decide +kernel) (reg_1_5_10 h)

theorem reg_1_2_10 (h : Regular (5,8,40)) : Regular (1,2,10) :=
  transfer (g := (2,5,10)) ⟨5,5,5,5,1,
    ((0,0,5),(1,0,0),(0,1,0)),
    [((0,5,0),(0,0,5),(1,0,0))]⟩
    (by decide +kernel) (reg_2_5_10 h)

theorem reg_1_8_40 (h : Regular (5,8,40)) : Regular (1,8,40) :=
  transfer (g := (5,8,40)) ⟨5,5,5,5,1,
    ((1,0,0),(0,0,5),(0,1,0)),
    [((5,0,0),(0,0,5),(0,1,0))]⟩
    (by decide +kernel) h

theorem reg_1_4_16 (h : Regular (1,1,16)) : Regular (1,4,16) :=
  transfer (g := (1,1,16)) ⟨1,2,4,2,3,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2)),
     ((2,0,0),(0,1,0),(0,0,2))]⟩
    (by decide +kernel) h

theorem reg_1_16_16 (h : Regular (1,1,16)) : Regular (1,16,16) :=
  transfer (g := (1,1,16)) ⟨1,4,16,8,531,
    ((0,4,0),(1,0,0),(0,0,1)),
    [((0,4,0),(1,0,0),(0,0,4)),
     ((4,0,0),(0,1,0),(0,0,4))]⟩
    (by decide +kernel) h

theorem reg_1_3_12 (h : Regular (1,3,36)) : Regular (1,3,12) :=
  transfer (g := (1,3,36)) ⟨3,3,3,3,1,
    ((0,3,0),(1,0,0),(0,0,1)),
    [((0,3,0),(1,0,0),(0,0,3))]⟩
    (by decide +kernel) h

theorem reg_1_3_4 (h : Regular (1,3,36)) : Regular (1,3,4) :=
  transfer (g := (1,3,12)) ⟨3,3,3,3,1,
    ((0,3,0),(1,0,0),(0,0,1)),
    [((0,3,0),(1,0,0),(0,0,3))]⟩
    (by decide +kernel) (reg_1_3_12 h)

theorem reg_1_1_9 (h : Regular (1,4,36)) : Regular (1,1,9) :=
  transfer (g := (1,4,36)) ⟨4,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) h

theorem reg_1_9_9 (h : Regular (1,4,36)) : Regular (1,9,9) :=
  transfer (g := (1,1,9)) ⟨1,3,3,3,3,
    ((0,3,0),(1,0,0),(0,0,1)),
    [((0,3,0),(1,0,0),(0,0,3)),
     ((3,0,0),(0,1,0),(0,0,3))]⟩
    (by decide +kernel) (reg_1_1_9 h)

theorem reg_1_6_18 (h : Regular (1,24,72)) : Regular (1,6,18) :=
  transfer (g := (1,24,72)) ⟨4,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) h

theorem reg_2_3_9 (h : Regular (1,24,72)) : Regular (2,3,9) :=
  transfer (g := (1,6,18)) ⟨2,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_6_18 h)

theorem reg_2_6_9 (h : Regular (8,9,24)) : Regular (2,6,9) :=
  transfer (g := (8,9,24)) ⟨4,2,2,2,1,
    ((1,0,0),(0,0,2),(0,1,0)),
    [((2,0,0),(0,0,2),(0,1,0))]⟩
    (by decide +kernel) h

theorem reg_1_3_18 (h : Regular (8,9,24)) : Regular (1,3,18) :=
  transfer (g := (2,6,9)) ⟨2,2,2,2,1,
    ((1,0,0),(0,1,0),(0,0,2)),
    [((2,0,0),(0,2,0),(0,0,1))]⟩
    (by decide +kernel) (reg_2_6_9 h)

theorem reg_3_16_48 (h : Regular (1,48,144)) : Regular (3,16,48) :=
  transfer (g := (1,48,144)) ⟨3,3,3,3,1,
    ((3,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,3,0),(0,0,3))]⟩
    (by decide +kernel) h

theorem reg_1_16_48 (h : Regular (1,48,144)) : Regular (1,16,48) :=
  transfer (g := (3,16,48)) ⟨3,3,3,3,1,
    ((1,0,0),(0,0,3),(0,1,0)),
    [((3,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) (reg_3_16_48 h)

theorem reg_1_8_32 (h : Regular (1,2,32)) : Regular (1,8,32) :=
  transfer (g := (1,2,32)) ⟨1,2,4,2,3,
    ((1,0,0),(0,2,0),(0,0,1)),
    [((2,0,0),(0,1,0),(0,0,2))]⟩
    (by decide +kernel) h

theorem reg_1_5_8 (h : Regular (1,5,40)) : Regular (1,5,8) :=
  transfer (g := (1,5,40)) ⟨5,5,5,5,1,
    ((0,5,0),(1,0,0),(0,0,1)),
    [((0,5,0),(1,0,0),(0,0,5))]⟩
    (by decide +kernel) h

def provedForms : List Triple :=
  [(1,1,1),
   (1,1,2),
   (1,1,4),
   (1,1,5),
   (1,1,8),
   (1,2,2),
   (1,2,3),
   (1,2,4),
   (1,2,6),
   (1,2,8),
   (1,2,16),
   (1,3,6),
   (1,4,4),
   (1,4,8),
   (1,5,5),
   (1,8,8),
   (1,8,16),
   (1,8,24),
   (2,3,6),
   (3,8,24)]

def remainingForms : List Triple :=
  [(1,6,16),
   (1,40,120),
   (1,1,24),
   (5,8,40),
   (1,1,16),
   (1,3,36),
   (1,4,36),
   (1,24,72),
   (8,9,24),
   (1,48,144),
   (1,2,32),
   (1,5,40),
   (1,5,25),
   (1,8,64)]

def Remaining : Prop := ∀ t ∈ remainingForms, Regular t

private theorem cons {x : Triple} {xs : List Triple} (hx : Regular x)
    (h : ∀ t ∈ xs, Regular t) : ∀ t ∈ x :: xs, Regular t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact hx
  · exact h _ ht

private theorem empty : ∀ t ∈ ([] : List Triple), Regular t := by simp

theorem proved_regular : ∀ t ∈ provedForms, Regular t := by
  refine cons (reg_1_1_1) ?_
  refine cons (reg_1_1_2) ?_
  refine cons (reg_1_1_4) ?_
  refine cons (reg_1_1_5) ?_
  refine cons (reg_1_1_8) ?_
  refine cons (reg_1_2_2) ?_
  refine cons (reg_1_2_3) ?_
  refine cons (reg_1_2_4) ?_
  refine cons (reg_1_2_6) ?_
  refine cons (reg_1_2_8) ?_
  refine cons (reg_1_2_16) ?_
  refine cons (reg_1_3_6) ?_
  refine cons (reg_1_4_4) ?_
  refine cons (reg_1_4_8) ?_
  refine cons (reg_1_5_5) ?_
  refine cons (reg_1_8_8) ?_
  refine cons (reg_1_8_16) ?_
  refine cons (reg_1_8_24) ?_
  refine cons (reg_2_3_6) ?_
  refine cons (reg_3_8_24) ?_
  exact empty

theorem table_regular (h : Remaining) : ∀ t ∈ listed, Regular t := by
  refine cons (reg_1_1_1) ?_
  refine cons (reg_1_1_2) ?_
  refine cons (reg_1_1_3 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_1_4) ?_
  refine cons (reg_1_1_5) ?_
  refine cons (reg_1_1_6 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_1_8) ?_
  refine cons (reg_1_1_9 (h (1,4,36) (by decide +kernel))) ?_
  refine cons (reg_1_1_12 (h (1,1,24) (by decide +kernel))) ?_
  refine cons (h (1,1,16) (by decide +kernel)) ?_
  refine cons (h (1,1,24) (by decide +kernel)) ?_
  refine cons (reg_1_2_2) ?_
  refine cons (reg_1_2_3) ?_
  refine cons (reg_1_2_4) ?_
  refine cons (reg_1_2_5 (h (5,8,40) (by decide +kernel))) ?_
  refine cons (reg_1_2_6) ?_
  refine cons (reg_1_2_8) ?_
  refine cons (reg_1_2_10 (h (5,8,40) (by decide +kernel))) ?_
  refine cons (reg_1_2_16) ?_
  refine cons (h (1,2,32) (by decide +kernel)) ?_
  refine cons (reg_1_3_3 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_3_4 (h (1,3,36) (by decide +kernel))) ?_
  refine cons (reg_1_3_6) ?_
  refine cons (reg_1_3_9 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_3_10 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_1_3_12 (h (1,3,36) (by decide +kernel))) ?_
  refine cons (reg_1_3_18 (h (8,9,24) (by decide +kernel))) ?_
  refine cons (reg_1_3_30 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (h (1,3,36) (by decide +kernel)) ?_
  refine cons (reg_1_4_4) ?_
  refine cons (reg_1_4_6 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_4_8) ?_
  refine cons (reg_1_4_12 (h (1,1,24) (by decide +kernel))) ?_
  refine cons (reg_1_4_16 (h (1,1,16) (by decide +kernel))) ?_
  refine cons (reg_1_4_24 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (h (1,4,36) (by decide +kernel)) ?_
  refine cons (reg_1_5_5) ?_
  refine cons (reg_1_5_8 (h (1,5,40) (by decide +kernel))) ?_
  refine cons (reg_1_5_10 (h (5,8,40) (by decide +kernel))) ?_
  refine cons (h (1,5,25) (by decide +kernel)) ?_
  refine cons (h (1,5,40) (by decide +kernel)) ?_
  refine cons (reg_1_6_6 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_6_9 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (h (1,6,16) (by decide +kernel)) ?_
  refine cons (reg_1_6_18 (h (1,24,72) (by decide +kernel))) ?_
  refine cons (reg_1_6_24 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_8_8) ?_
  refine cons (reg_1_8_16) ?_
  refine cons (reg_1_8_24) ?_
  refine cons (reg_1_8_32 (h (1,2,32) (by decide +kernel))) ?_
  refine cons (reg_1_8_40 (h (5,8,40) (by decide +kernel))) ?_
  refine cons (h (1,8,64) (by decide +kernel)) ?_
  refine cons (reg_1_9_9 (h (1,4,36) (by decide +kernel))) ?_
  refine cons (reg_1_9_12 (h (1,1,24) (by decide +kernel))) ?_
  refine cons (reg_1_9_24 (h (1,1,24) (by decide +kernel))) ?_
  refine cons (reg_1_10_30 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_1_12_12 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_16_16 (h (1,1,16) (by decide +kernel))) ?_
  refine cons (reg_1_16_24 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_16_48 (h (1,48,144) (by decide +kernel))) ?_
  refine cons (reg_1_24_24 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (h (1,24,72) (by decide +kernel)) ?_
  refine cons (h (1,40,120) (by decide +kernel)) ?_
  refine cons (h (1,48,144) (by decide +kernel)) ?_
  refine cons (reg_2_2_3 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_2_3_3 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_2_3_6) ?_
  refine cons (reg_2_3_8 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_2_3_9 (h (1,24,72) (by decide +kernel))) ?_
  refine cons (reg_2_3_12 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_2_3_18 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_2_3_48 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_2_5_6 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_2_5_10 (h (5,8,40) (by decide +kernel))) ?_
  refine cons (reg_2_5_15 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_2_6_9 (h (8,9,24) (by decide +kernel))) ?_
  refine cons (reg_2_6_15 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_3_3_4 (h (1,1,24) (by decide +kernel))) ?_
  refine cons (reg_3_3_8 (h (1,1,24) (by decide +kernel))) ?_
  refine cons (reg_3_4_4 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_3_4_12 (h (1,1,24) (by decide +kernel))) ?_
  refine cons (reg_3_4_36 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_3_8_8 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_3_8_12 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_3_8_24) ?_
  refine cons (reg_3_8_48 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_3_8_72 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_3_10_30 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_3_16_48 (h (1,48,144) (by decide +kernel))) ?_
  refine cons (reg_3_40_120 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_5_6_15 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_5_8_24 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (h (5,8,40) (by decide +kernel)) ?_
  refine cons (h (8,9,24) (by decide +kernel)) ?_
  refine cons (reg_8_15_24 (h (1,40,120) (by decide +kernel))) ?_
  exact empty

theorem jonesPall_iff : JonesPall ↔ Remaining := by
  have subset : remainingForms.all (fun t => decide (t ∈ listed)) = true := by
    decide +kernel
  constructor
  · intro jp t ht
    exact jp t.1 t.2.1 t.2.2 (of_decide_eq_true (List.all_eq_true.mp subset t ht))
  · exact fun h A B C hmem => table_regular h (A,B,C) hmem

end Octahedral.Transfer
