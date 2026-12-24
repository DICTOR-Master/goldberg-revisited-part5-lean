module

public import GoldbergFurther.P5KFf

@[expose] public section

/-!
# The further nine-faced space-filler 216-135, a Dirichlet region of the group I4_132, fills space (part 7)

Part 7 of the separation check of `p5kfCert` (module `P5KF`): copies 7 to 8.
-/

namespace GoldbergRevisited

open Set

section P5KFg


theorem p5kfCert_c7_4 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_5 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_6 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_7 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_8 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_9 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_10 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_11 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_12 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_13 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_14 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_15 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_16 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_17 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_18 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_19 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_20 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_21 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_22 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c7_23 : p5kfCert.sepCell ⟨7, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kfCert_row7 : p5kfCert.sepRow ⟨7, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kfCert_c7_0, p5kfCert_c7_1, p5kfCert_c7_2, p5kfCert_c7_3, p5kfCert_c7_4, p5kfCert_c7_5, p5kfCert_c7_6, p5kfCert_c7_7, p5kfCert_c7_8, p5kfCert_c7_9, p5kfCert_c7_10, p5kfCert_c7_11, p5kfCert_c7_12, p5kfCert_c7_13, p5kfCert_c7_14, p5kfCert_c7_15, p5kfCert_c7_16, p5kfCert_c7_17, p5kfCert_c7_18, p5kfCert_c7_19, p5kfCert_c7_20, p5kfCert_c7_21, p5kfCert_c7_22, p5kfCert_c7_23]

theorem p5kfCert_tet7 : p5kfCert.tetRow ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_0 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_1 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_2 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_3 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_4 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_5 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_6 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_7 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_8 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_9 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_10 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

end P5KFg

end GoldbergRevisited
