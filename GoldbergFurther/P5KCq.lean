module

public import GoldbergFurther.P5KCp

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 17)

Part 17 of the separation check of `p5kcCert` (module `P5KC`): copies 6 to 7.
-/

namespace GoldbergRevisited

open Set

section P5KCq


theorem p5kcCert_c6_21 : p5kcCert.sepCell ⟨6, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c6_22 : p5kcCert.sepCell ⟨6, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c6_23 : p5kcCert.sepCell ⟨6, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row6 : p5kcCert.sepRow ⟨6, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c6_0, p5kcCert_c6_1, p5kcCert_c6_2, p5kcCert_c6_3, p5kcCert_c6_4, p5kcCert_c6_5, p5kcCert_c6_6, p5kcCert_c6_7, p5kcCert_c6_8, p5kcCert_c6_9, p5kcCert_c6_10, p5kcCert_c6_11, p5kcCert_c6_12, p5kcCert_c6_13, p5kcCert_c6_14, p5kcCert_c6_15, p5kcCert_c6_16, p5kcCert_c6_17, p5kcCert_c6_18, p5kcCert_c6_19, p5kcCert_c6_20, p5kcCert_c6_21, p5kcCert_c6_22, p5kcCert_c6_23]

theorem p5kcCert_tet6 : p5kcCert.tetRow ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c7_0 : p5kcCert.sepCell ⟨7, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c7_1 : p5kcCert.sepCell ⟨7, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c7_2 : p5kcCert.sepCell ⟨7, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c7_3 : p5kcCert.sepCell ⟨7, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c7_4 : p5kcCert.sepCell ⟨7, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c7_5 : p5kcCert.sepCell ⟨7, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c7_6 : p5kcCert.sepCell ⟨7, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

end P5KCq

end GoldbergRevisited
