module

public import GoldbergFurther.P5KCr

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 19)

Part 19 of the separation check of `p5kcCert` (module `P5KC`): copies 7 to 8.
-/

namespace GoldbergRevisited

open Set

section P5KCs


theorem p5kcCert_c7_18 : p5kcCert.sepCell ⟨7, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c7_19 : p5kcCert.sepCell ⟨7, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c7_20 : p5kcCert.sepCell ⟨7, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c7_21 : p5kcCert.sepCell ⟨7, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c7_22 : p5kcCert.sepCell ⟨7, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c7_23 : p5kcCert.sepCell ⟨7, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row7 : p5kcCert.sepRow ⟨7, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c7_0, p5kcCert_c7_1, p5kcCert_c7_2, p5kcCert_c7_3, p5kcCert_c7_4, p5kcCert_c7_5, p5kcCert_c7_6, p5kcCert_c7_7, p5kcCert_c7_8, p5kcCert_c7_9, p5kcCert_c7_10, p5kcCert_c7_11, p5kcCert_c7_12, p5kcCert_c7_13, p5kcCert_c7_14, p5kcCert_c7_15, p5kcCert_c7_16, p5kcCert_c7_17, p5kcCert_c7_18, p5kcCert_c7_19, p5kcCert_c7_20, p5kcCert_c7_21, p5kcCert_c7_22, p5kcCert_c7_23]

theorem p5kcCert_tet7 : p5kcCert.tetRow ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c8_0 : p5kcCert.sepCell ⟨8, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c8_1 : p5kcCert.sepCell ⟨8, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c8_2 : p5kcCert.sepCell ⟨8, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c8_3 : p5kcCert.sepCell ⟨8, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

end P5KCs

end GoldbergRevisited
