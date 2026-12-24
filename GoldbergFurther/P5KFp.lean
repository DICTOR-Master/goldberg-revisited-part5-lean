module

public import GoldbergFurther.P5KFo

@[expose] public section

/-!
# The further nine-faced space-filler 216-135, a Dirichlet region of the group I4_132, fills space (part 16)

Part 16 of the separation check of `p5kfCert` (module `P5KF`): copies 18 to 19.
-/

namespace GoldbergRevisited

open Set

section P5KFp


theorem p5kfCert_c18_17 : p5kfCert.sepCell ⟨18, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c18_18 : p5kfCert.sepCell ⟨18, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c18_19 : p5kfCert.sepCell ⟨18, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c18_20 : p5kfCert.sepCell ⟨18, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c18_21 : p5kfCert.sepCell ⟨18, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c18_22 : p5kfCert.sepCell ⟨18, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c18_23 : p5kfCert.sepCell ⟨18, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kfCert_row18 : p5kfCert.sepRow ⟨18, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kfCert_c18_0, p5kfCert_c18_1, p5kfCert_c18_2, p5kfCert_c18_3, p5kfCert_c18_4, p5kfCert_c18_5, p5kfCert_c18_6, p5kfCert_c18_7, p5kfCert_c18_8, p5kfCert_c18_9, p5kfCert_c18_10, p5kfCert_c18_11, p5kfCert_c18_12, p5kfCert_c18_13, p5kfCert_c18_14, p5kfCert_c18_15, p5kfCert_c18_16, p5kfCert_c18_17, p5kfCert_c18_18, p5kfCert_c18_19, p5kfCert_c18_20, p5kfCert_c18_21, p5kfCert_c18_22, p5kfCert_c18_23]

theorem p5kfCert_tet18 : p5kfCert.tetRow ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_0 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_1 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_2 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_3 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_4 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_5 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_6 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_7 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_8 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_9 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_10 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_11 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_12 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_13 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_14 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_15 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_16 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_17 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_18 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_19 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_20 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_21 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_22 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c19_23 : p5kfCert.sepCell ⟨19, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kfCert_row19 : p5kfCert.sepRow ⟨19, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kfCert_c19_0, p5kfCert_c19_1, p5kfCert_c19_2, p5kfCert_c19_3, p5kfCert_c19_4, p5kfCert_c19_5, p5kfCert_c19_6, p5kfCert_c19_7, p5kfCert_c19_8, p5kfCert_c19_9, p5kfCert_c19_10, p5kfCert_c19_11, p5kfCert_c19_12, p5kfCert_c19_13, p5kfCert_c19_14, p5kfCert_c19_15, p5kfCert_c19_16, p5kfCert_c19_17, p5kfCert_c19_18, p5kfCert_c19_19, p5kfCert_c19_20, p5kfCert_c19_21, p5kfCert_c19_22, p5kfCert_c19_23]

end P5KFp

end GoldbergRevisited
