module

public import GoldbergFurther.P5KCy

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 26)

Part 26 of the separation check of `p5kcCert` (module `P5KC`): copies 10 to 11.
-/

namespace GoldbergRevisited

open Set

section P5KCza


theorem p5kcCert_c10_20 : p5kcCert.sepCell ⟨10, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c10_21 : p5kcCert.sepCell ⟨10, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c10_22 : p5kcCert.sepCell ⟨10, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c10_23 : p5kcCert.sepCell ⟨10, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row10 : p5kcCert.sepRow ⟨10, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c10_0, p5kcCert_c10_1, p5kcCert_c10_2, p5kcCert_c10_3, p5kcCert_c10_4, p5kcCert_c10_5, p5kcCert_c10_6, p5kcCert_c10_7, p5kcCert_c10_8, p5kcCert_c10_9, p5kcCert_c10_10, p5kcCert_c10_11, p5kcCert_c10_12, p5kcCert_c10_13, p5kcCert_c10_14, p5kcCert_c10_15, p5kcCert_c10_16, p5kcCert_c10_17, p5kcCert_c10_18, p5kcCert_c10_19, p5kcCert_c10_20, p5kcCert_c10_21, p5kcCert_c10_22, p5kcCert_c10_23]

theorem p5kcCert_tet10 : p5kcCert.tetRow ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c11_0 : p5kcCert.sepCell ⟨11, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c11_1 : p5kcCert.sepCell ⟨11, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c11_2 : p5kcCert.sepCell ⟨11, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c11_3 : p5kcCert.sepCell ⟨11, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c11_4 : p5kcCert.sepCell ⟨11, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c11_5 : p5kcCert.sepCell ⟨11, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

end P5KCza

end GoldbergRevisited
