module

public import GoldbergFurther.P5KFe

@[expose] public section

/-!
# The further nine-faced space-filler 216-135, a Dirichlet region of the group I4_132, fills space (part 6)

Part 6 of the separation check of `p5kfCert` (module `P5KF`): copies 5 to 7.
-/

namespace GoldbergRevisited

open Set

section P5KFf


theorem p5kfCert_c5_22 : p5kfCert.sepCell ⟨5, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c5_23 : p5kfCert.sepCell ⟨5, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kfCert_row5 : p5kfCert.sepRow ⟨5, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kfCert_c5_0, p5kfCert_c5_1, p5kfCert_c5_2, p5kfCert_c5_3, p5kfCert_c5_4, p5kfCert_c5_5, p5kfCert_c5_6, p5kfCert_c5_7, p5kfCert_c5_8, p5kfCert_c5_9, p5kfCert_c5_10, p5kfCert_c5_11, p5kfCert_c5_12, p5kfCert_c5_13, p5kfCert_c5_14, p5kfCert_c5_15, p5kfCert_c5_16, p5kfCert_c5_17, p5kfCert_c5_18, p5kfCert_c5_19, p5kfCert_c5_20, p5kfCert_c5_21, p5kfCert_c5_22, p5kfCert_c5_23]

theorem p5kfCert_tet5 : p5kfCert.tetRow ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_0 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_1 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_2 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_3 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_4 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_5 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_6 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_7 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_8 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_9 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_10 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_11 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_12 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_13 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_14 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_15 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_16 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_17 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_18 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_19 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_20 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_21 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_22 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c6_23 : p5kfCert.sepCell ⟨6, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kfCert_row6 : p5kfCert.sepRow ⟨6, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kfCert_c6_0, p5kfCert_c6_1, p5kfCert_c6_2, p5kfCert_c6_3, p5kfCert_c6_4, p5kfCert_c6_5, p5kfCert_c6_6, p5kfCert_c6_7, p5kfCert_c6_8, p5kfCert_c6_9, p5kfCert_c6_10, p5kfCert_c6_11, p5kfCert_c6_12, p5kfCert_c6_13, p5kfCert_c6_14, p5kfCert_c6_15, p5kfCert_c6_16, p5kfCert_c6_17, p5kfCert_c6_18, p5kfCert_c6_19, p5kfCert_c6_20, p5kfCert_c6_21, p5kfCert_c6_22, p5kfCert_c6_23]

theorem p5kfCert_tet6 : p5kfCert.tetRow ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_0 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_1 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_2 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_3 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

end P5KFf

end GoldbergRevisited
