module

public import GoldbergFurther.P5KCzp

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 42)

Part 42 of the separation check of `p5kcCert` (module `P5KC`): copies 17 to 18.
-/

namespace GoldbergRevisited

open Set

section P5KCzq


theorem p5kcCert_c17_21 : p5kcCert.sepCell ⟨17, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c17_22 : p5kcCert.sepCell ⟨17, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c17_23 : p5kcCert.sepCell ⟨17, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row17 : p5kcCert.sepRow ⟨17, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c17_0, p5kcCert_c17_1, p5kcCert_c17_2, p5kcCert_c17_3, p5kcCert_c17_4, p5kcCert_c17_5, p5kcCert_c17_6, p5kcCert_c17_7, p5kcCert_c17_8, p5kcCert_c17_9, p5kcCert_c17_10, p5kcCert_c17_11, p5kcCert_c17_12, p5kcCert_c17_13, p5kcCert_c17_14, p5kcCert_c17_15, p5kcCert_c17_16, p5kcCert_c17_17, p5kcCert_c17_18, p5kcCert_c17_19, p5kcCert_c17_20, p5kcCert_c17_21, p5kcCert_c17_22, p5kcCert_c17_23]

theorem p5kcCert_tet17 : p5kcCert.tetRow ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c18_0 : p5kcCert.sepCell ⟨18, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c18_1 : p5kcCert.sepCell ⟨18, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c18_2 : p5kcCert.sepCell ⟨18, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c18_3 : p5kcCert.sepCell ⟨18, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c18_4 : p5kcCert.sepCell ⟨18, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c18_5 : p5kcCert.sepCell ⟨18, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c18_6 : p5kcCert.sepCell ⟨18, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

end P5KCzq

end GoldbergRevisited
