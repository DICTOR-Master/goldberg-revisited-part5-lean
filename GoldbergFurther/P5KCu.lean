module

public import GoldbergFurther.P5KCt

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 21)

Part 21 of the separation check of `p5kcCert` (module `P5KC`): copies 8 to 9.
-/

namespace GoldbergRevisited

open Set

section P5KCu


theorem p5kcCert_c8_15 : p5kcCert.sepCell ⟨8, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c8_16 : p5kcCert.sepCell ⟨8, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c8_17 : p5kcCert.sepCell ⟨8, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c8_18 : p5kcCert.sepCell ⟨8, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c8_19 : p5kcCert.sepCell ⟨8, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c8_20 : p5kcCert.sepCell ⟨8, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c8_21 : p5kcCert.sepCell ⟨8, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c8_22 : p5kcCert.sepCell ⟨8, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c8_23 : p5kcCert.sepCell ⟨8, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row8 : p5kcCert.sepRow ⟨8, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c8_0, p5kcCert_c8_1, p5kcCert_c8_2, p5kcCert_c8_3, p5kcCert_c8_4, p5kcCert_c8_5, p5kcCert_c8_6, p5kcCert_c8_7, p5kcCert_c8_8, p5kcCert_c8_9, p5kcCert_c8_10, p5kcCert_c8_11, p5kcCert_c8_12, p5kcCert_c8_13, p5kcCert_c8_14, p5kcCert_c8_15, p5kcCert_c8_16, p5kcCert_c8_17, p5kcCert_c8_18, p5kcCert_c8_19, p5kcCert_c8_20, p5kcCert_c8_21, p5kcCert_c8_22, p5kcCert_c8_23]

theorem p5kcCert_tet8 : p5kcCert.tetRow ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c9_0 : p5kcCert.sepCell ⟨9, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

end P5KCu

end GoldbergRevisited
