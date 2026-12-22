namespace LtsAssembly

theorem reduce_cover (grid : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1.H4) : OMA.R_oeis_a282349_R1_H2_R1_H2_R2.H3 :=
  OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1.main LtsCheckPeriod.result LtsCheckDigits.result LtsCheckUniform.result grid

theorem from_residual (grid : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1.H4) : type_of% @OMA.S_oeis_a282349.main :=
  OMA.R_oeis_a282349_R1.main LtsCheckBase.result
    (OMA.R_oeis_a282349_R1_H2_R1.main LtsCheckSmall.result
      (OMA.R_oeis_a282349_R1_H2_R1_H2_R2.main LtsCheckFive.result LtsCheckForms.result (reduce_cover grid)))

theorem second_from_residual (grid : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1.H4) : type_of% @OMA.S_oeis_a131280.main := by
  intro n
  obtain ⟨x,hx⟩ := from_residual grid n
  exact ⟨x, hx.symm⟩

end LtsAssembly

#print axioms LtsAssembly.from_residual
#print axioms LtsAssembly.second_from_residual
