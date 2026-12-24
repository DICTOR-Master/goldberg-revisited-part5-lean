module

public import GoldbergFurther.P5KCzb

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 28)

Part 28 of the separation check of `p5kcCert` (module `P5KC`): copies 11 to 12.
-/

namespace GoldbergRevisited

open Set

section P5KCzc


theorem p5kcCert_c11_17 : p5kcCert.sepCell ⟨11, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c11_18 : p5kcCert.sepCell ⟨11, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c11_19 : p5kcCert.sepCell ⟨11, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c11_20 : p5kcCert.sepCell ⟨11, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c11_21 : p5kcCert.sepCell ⟨11, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c11_22 : p5kcCert.sepCell ⟨11, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c11_23 : p5kcCert.sepCell ⟨11, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row11 : p5kcCert.sepRow ⟨11, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c11_0, p5kcCert_c11_1, p5kcCert_c11_2, p5kcCert_c11_3, p5kcCert_c11_4, p5kcCert_c11_5, p5kcCert_c11_6, p5kcCert_c11_7, p5kcCert_c11_8, p5kcCert_c11_9, p5kcCert_c11_10, p5kcCert_c11_11, p5kcCert_c11_12, p5kcCert_c11_13, p5kcCert_c11_14, p5kcCert_c11_15, p5kcCert_c11_16, p5kcCert_c11_17, p5kcCert_c11_18, p5kcCert_c11_19, p5kcCert_c11_20, p5kcCert_c11_21, p5kcCert_c11_22, p5kcCert_c11_23]

theorem p5kcCert_tet11 : p5kcCert.tetRow ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c12_0 : p5kcCert.sepCell ⟨12, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c12_1 : p5kcCert.sepCell ⟨12, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c12_2 : p5kcCert.sepCell ⟨12, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

end P5KCzc

end GoldbergRevisited
