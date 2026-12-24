module

public import GoldbergFurther.P5KCzw

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 49)

Part 49 of the separation check of `p5kcCert` (module `P5KC`): copies 20 to 21.
-/

namespace GoldbergRevisited

open Set

section P5KCzx


theorem p5kcCert_c20_23 : p5kcCert.sepCell ⟨20, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row20 : p5kcCert.sepRow ⟨20, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c20_0, p5kcCert_c20_1, p5kcCert_c20_2, p5kcCert_c20_3, p5kcCert_c20_4, p5kcCert_c20_5, p5kcCert_c20_6, p5kcCert_c20_7, p5kcCert_c20_8, p5kcCert_c20_9, p5kcCert_c20_10, p5kcCert_c20_11, p5kcCert_c20_12, p5kcCert_c20_13, p5kcCert_c20_14, p5kcCert_c20_15, p5kcCert_c20_16, p5kcCert_c20_17, p5kcCert_c20_18, p5kcCert_c20_19, p5kcCert_c20_20, p5kcCert_c20_21, p5kcCert_c20_22, p5kcCert_c20_23]

theorem p5kcCert_tet20 : p5kcCert.tetRow ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c21_0 : p5kcCert.sepCell ⟨21, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c21_1 : p5kcCert.sepCell ⟨21, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c21_2 : p5kcCert.sepCell ⟨21, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c21_3 : p5kcCert.sepCell ⟨21, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c21_4 : p5kcCert.sepCell ⟨21, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c21_5 : p5kcCert.sepCell ⟨21, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c21_6 : p5kcCert.sepCell ⟨21, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c21_7 : p5kcCert.sepCell ⟨21, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c21_8 : p5kcCert.sepCell ⟨21, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

end P5KCzx

end GoldbergRevisited
