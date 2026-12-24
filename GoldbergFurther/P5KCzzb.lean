module

public import GoldbergFurther.P5KCzza

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 53)

Part 53 of the separation check of `p5kcCert` (module `P5KC`): copies 22 to 23.
-/

namespace GoldbergRevisited

open Set

section P5KCzzb


theorem p5kcCert_c22_17 : p5kcCert.sepCell ⟨22, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c22_18 : p5kcCert.sepCell ⟨22, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c22_19 : p5kcCert.sepCell ⟨22, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c22_20 : p5kcCert.sepCell ⟨22, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c22_21 : p5kcCert.sepCell ⟨22, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c22_22 : p5kcCert.sepCell ⟨22, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c22_23 : p5kcCert.sepCell ⟨22, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row22 : p5kcCert.sepRow ⟨22, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c22_0, p5kcCert_c22_1, p5kcCert_c22_2, p5kcCert_c22_3, p5kcCert_c22_4, p5kcCert_c22_5, p5kcCert_c22_6, p5kcCert_c22_7, p5kcCert_c22_8, p5kcCert_c22_9, p5kcCert_c22_10, p5kcCert_c22_11, p5kcCert_c22_12, p5kcCert_c22_13, p5kcCert_c22_14, p5kcCert_c22_15, p5kcCert_c22_16, p5kcCert_c22_17, p5kcCert_c22_18, p5kcCert_c22_19, p5kcCert_c22_20, p5kcCert_c22_21, p5kcCert_c22_22, p5kcCert_c22_23]

theorem p5kcCert_tet22 : p5kcCert.tetRow ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c23_0 : p5kcCert.sepCell ⟨23, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c23_1 : p5kcCert.sepCell ⟨23, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c23_2 : p5kcCert.sepCell ⟨23, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

end P5KCzzb

end GoldbergRevisited
