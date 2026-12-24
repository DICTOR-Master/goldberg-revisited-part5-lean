module

public import GoldbergFurther.P5KCzd

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 30)

Part 30 of the separation check of `p5kcCert` (module `P5KC`): copies 12 to 12.
-/

namespace GoldbergRevisited

open Set

section P5KCze


theorem p5kcCert_c12_14 : p5kcCert.sepCell ⟨12, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c12_15 : p5kcCert.sepCell ⟨12, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c12_16 : p5kcCert.sepCell ⟨12, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c12_17 : p5kcCert.sepCell ⟨12, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c12_18 : p5kcCert.sepCell ⟨12, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c12_19 : p5kcCert.sepCell ⟨12, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c12_20 : p5kcCert.sepCell ⟨12, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c12_21 : p5kcCert.sepCell ⟨12, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c12_22 : p5kcCert.sepCell ⟨12, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c12_23 : p5kcCert.sepCell ⟨12, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row12 : p5kcCert.sepRow ⟨12, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c12_0, p5kcCert_c12_1, p5kcCert_c12_2, p5kcCert_c12_3, p5kcCert_c12_4, p5kcCert_c12_5, p5kcCert_c12_6, p5kcCert_c12_7, p5kcCert_c12_8, p5kcCert_c12_9, p5kcCert_c12_10, p5kcCert_c12_11, p5kcCert_c12_12, p5kcCert_c12_13, p5kcCert_c12_14, p5kcCert_c12_15, p5kcCert_c12_16, p5kcCert_c12_17, p5kcCert_c12_18, p5kcCert_c12_19, p5kcCert_c12_20, p5kcCert_c12_21, p5kcCert_c12_22, p5kcCert_c12_23]

theorem p5kcCert_tet12 : p5kcCert.tetRow ⟨12, by decide⟩ = true := by decide +kernel

end P5KCze

end GoldbergRevisited
