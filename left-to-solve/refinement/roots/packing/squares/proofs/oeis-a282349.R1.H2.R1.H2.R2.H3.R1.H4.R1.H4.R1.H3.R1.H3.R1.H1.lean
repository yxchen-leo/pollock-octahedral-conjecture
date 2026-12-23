import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1

-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H1
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Cubic interpolation from opposite corners of an integer square.

namespace PollockSquareCorners

lemma growth (a b t : ℕ) (hab : a ≤ b) :
    (a+t)^3+b^3 ≤ a^3+(b+t)^3 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hab
  calc
    _ ≤ (a+t)^3+(a+r)^3+3*r*t*(2*a+r+t) := Nat.le_add_right _ _
    _ = _ := by ring

end PollockSquareCorners

theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro y z Y Z h J c L U hY hy hZ hz lower upper eq l u
  have hJ : J ≤ y+z := by omega
  obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le hJ
  refine ⟨b,by omega,eb.symm,?_,?_⟩
  · have p := PollockSquareCorners.growth c Y (y-Y) (by omega)
    rw [show Y+(y-Y) = y by omega] at p
    have q := Nat.pow_le_pow_left (show b+1 ≤ c+(y-Y) by omega) 3
    omega
  · have p := PollockSquareCorners.growth (b+1) (y+1) (Y+h-(y+1)) (by omega)
    rw [show y+1+(Y+h-(y+1)) = Y+h by omega] at p
    have q := Nat.pow_le_pow_left (show c ≤ b+1+(Y+h-(y+1)) by omega) 3
    omega
