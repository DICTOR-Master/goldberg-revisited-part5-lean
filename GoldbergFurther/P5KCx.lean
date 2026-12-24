module

public import GoldbergFurther.P5KCw

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 24)

Part 24 of the separation check of `p5kcCert` (module `P5KC`): copies 9 to 10.
-/

namespace GoldbergRevisited

open Set

section P5KCx


theorem p5kcCert_c9_23 : p5kcCert.sepCell ⟨9, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row9 : p5kcCert.sepRow ⟨9, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c9_0, p5kcCert_c9_1, p5kcCert_c9_2, p5kcCert_c9_3, p5kcCert_c9_4, p5kcCert_c9_5, p5kcCert_c9_6, p5kcCert_c9_7, p5kcCert_c9_8, p5kcCert_c9_9, p5kcCert_c9_10, p5kcCert_c9_11, p5kcCert_c9_12, p5kcCert_c9_13, p5kcCert_c9_14, p5kcCert_c9_15, p5kcCert_c9_16, p5kcCert_c9_17, p5kcCert_c9_18, p5kcCert_c9_19, p5kcCert_c9_20, p5kcCert_c9_21, p5kcCert_c9_22, p5kcCert_c9_23]

theorem p5kcCert_tet9 : p5kcCert.tetRow ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c10_0 : p5kcCert.sepCell ⟨10, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c10_1 : p5kcCert.sepCell ⟨10, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c10_2 : p5kcCert.sepCell ⟨10, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c10_3 : p5kcCert.sepCell ⟨10, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c10_4 : p5kcCert.sepCell ⟨10, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c10_5 : p5kcCert.sepCell ⟨10, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c10_6 : p5kcCert.sepCell ⟨10, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c10_7 : p5kcCert.sepCell ⟨10, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c10_8 : p5kcCert.sepCell ⟨10, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

end P5KCx

end GoldbergRevisited
