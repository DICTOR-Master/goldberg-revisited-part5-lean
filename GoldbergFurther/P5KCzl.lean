module

public import GoldbergFurther.P5KCzk

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 37)

Part 37 of the separation check of `p5kcCert` (module `P5KC`): copies 15 to 16.
-/

namespace GoldbergRevisited

open Set

section P5KCzl


theorem p5kcCert_c15_16 : p5kcCert.sepCell ⟨15, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c15_17 : p5kcCert.sepCell ⟨15, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c15_18 : p5kcCert.sepCell ⟨15, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c15_19 : p5kcCert.sepCell ⟨15, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c15_20 : p5kcCert.sepCell ⟨15, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c15_21 : p5kcCert.sepCell ⟨15, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c15_22 : p5kcCert.sepCell ⟨15, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c15_23 : p5kcCert.sepCell ⟨15, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row15 : p5kcCert.sepRow ⟨15, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c15_0, p5kcCert_c15_1, p5kcCert_c15_2, p5kcCert_c15_3, p5kcCert_c15_4, p5kcCert_c15_5, p5kcCert_c15_6, p5kcCert_c15_7, p5kcCert_c15_8, p5kcCert_c15_9, p5kcCert_c15_10, p5kcCert_c15_11, p5kcCert_c15_12, p5kcCert_c15_13, p5kcCert_c15_14, p5kcCert_c15_15, p5kcCert_c15_16, p5kcCert_c15_17, p5kcCert_c15_18, p5kcCert_c15_19, p5kcCert_c15_20, p5kcCert_c15_21, p5kcCert_c15_22, p5kcCert_c15_23]

theorem p5kcCert_tet15 : p5kcCert.tetRow ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c16_0 : p5kcCert.sepCell ⟨16, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c16_1 : p5kcCert.sepCell ⟨16, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end P5KCzl

end GoldbergRevisited
