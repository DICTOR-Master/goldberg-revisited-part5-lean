module

public import GoldbergFurther.P5KCzg

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 33)

Part 33 of the separation check of `p5kcCert` (module `P5KC`): copies 13 to 14.
-/

namespace GoldbergRevisited

open Set

section P5KCzh


theorem p5kcCert_c13_22 : p5kcCert.sepCell ⟨13, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c13_23 : p5kcCert.sepCell ⟨13, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row13 : p5kcCert.sepRow ⟨13, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c13_0, p5kcCert_c13_1, p5kcCert_c13_2, p5kcCert_c13_3, p5kcCert_c13_4, p5kcCert_c13_5, p5kcCert_c13_6, p5kcCert_c13_7, p5kcCert_c13_8, p5kcCert_c13_9, p5kcCert_c13_10, p5kcCert_c13_11, p5kcCert_c13_12, p5kcCert_c13_13, p5kcCert_c13_14, p5kcCert_c13_15, p5kcCert_c13_16, p5kcCert_c13_17, p5kcCert_c13_18, p5kcCert_c13_19, p5kcCert_c13_20, p5kcCert_c13_21, p5kcCert_c13_22, p5kcCert_c13_23]

theorem p5kcCert_tet13 : p5kcCert.tetRow ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c14_0 : p5kcCert.sepCell ⟨14, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c14_1 : p5kcCert.sepCell ⟨14, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c14_2 : p5kcCert.sepCell ⟨14, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c14_3 : p5kcCert.sepCell ⟨14, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c14_4 : p5kcCert.sepCell ⟨14, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c14_5 : p5kcCert.sepCell ⟨14, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c14_6 : p5kcCert.sepCell ⟨14, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c14_7 : p5kcCert.sepCell ⟨14, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

end P5KCzh

end GoldbergRevisited
