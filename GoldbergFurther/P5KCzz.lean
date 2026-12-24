module

public import GoldbergFurther.P5KCzy

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 51)

Part 51 of the separation check of `p5kcCert` (module `P5KC`): copies 21 to 22.
-/

namespace GoldbergRevisited

open Set

section P5KCzz


theorem p5kcCert_c21_20 : p5kcCert.sepCell ⟨21, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c21_21 : p5kcCert.sepCell ⟨21, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c21_22 : p5kcCert.sepCell ⟨21, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c21_23 : p5kcCert.sepCell ⟨21, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row21 : p5kcCert.sepRow ⟨21, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c21_0, p5kcCert_c21_1, p5kcCert_c21_2, p5kcCert_c21_3, p5kcCert_c21_4, p5kcCert_c21_5, p5kcCert_c21_6, p5kcCert_c21_7, p5kcCert_c21_8, p5kcCert_c21_9, p5kcCert_c21_10, p5kcCert_c21_11, p5kcCert_c21_12, p5kcCert_c21_13, p5kcCert_c21_14, p5kcCert_c21_15, p5kcCert_c21_16, p5kcCert_c21_17, p5kcCert_c21_18, p5kcCert_c21_19, p5kcCert_c21_20, p5kcCert_c21_21, p5kcCert_c21_22, p5kcCert_c21_23]

theorem p5kcCert_tet21 : p5kcCert.tetRow ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c22_0 : p5kcCert.sepCell ⟨22, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c22_1 : p5kcCert.sepCell ⟨22, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c22_2 : p5kcCert.sepCell ⟨22, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c22_3 : p5kcCert.sepCell ⟨22, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c22_4 : p5kcCert.sepCell ⟨22, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c22_5 : p5kcCert.sepCell ⟨22, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

end P5KCzz

end GoldbergRevisited
