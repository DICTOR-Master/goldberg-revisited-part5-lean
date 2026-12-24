module

public import GoldbergFurther.P5KCzr

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 44)

Part 44 of the separation check of `p5kcCert` (module `P5KC`): copies 18 to 19.
-/

namespace GoldbergRevisited

open Set

section P5KCzs


theorem p5kcCert_c18_18 : p5kcCert.sepCell ⟨18, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c18_19 : p5kcCert.sepCell ⟨18, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c18_20 : p5kcCert.sepCell ⟨18, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c18_21 : p5kcCert.sepCell ⟨18, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c18_22 : p5kcCert.sepCell ⟨18, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c18_23 : p5kcCert.sepCell ⟨18, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row18 : p5kcCert.sepRow ⟨18, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c18_0, p5kcCert_c18_1, p5kcCert_c18_2, p5kcCert_c18_3, p5kcCert_c18_4, p5kcCert_c18_5, p5kcCert_c18_6, p5kcCert_c18_7, p5kcCert_c18_8, p5kcCert_c18_9, p5kcCert_c18_10, p5kcCert_c18_11, p5kcCert_c18_12, p5kcCert_c18_13, p5kcCert_c18_14, p5kcCert_c18_15, p5kcCert_c18_16, p5kcCert_c18_17, p5kcCert_c18_18, p5kcCert_c18_19, p5kcCert_c18_20, p5kcCert_c18_21, p5kcCert_c18_22, p5kcCert_c18_23]

theorem p5kcCert_tet18 : p5kcCert.tetRow ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c19_0 : p5kcCert.sepCell ⟨19, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c19_1 : p5kcCert.sepCell ⟨19, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c19_2 : p5kcCert.sepCell ⟨19, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c19_3 : p5kcCert.sepCell ⟨19, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

end P5KCzs

end GoldbergRevisited
