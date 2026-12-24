module

public import GoldbergFurther.P5KCzt

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 46)

Part 46 of the separation check of `p5kcCert` (module `P5KC`): copies 19 to 20.
-/

namespace GoldbergRevisited

open Set

section P5KCzu


theorem p5kcCert_c19_15 : p5kcCert.sepCell ⟨19, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c19_16 : p5kcCert.sepCell ⟨19, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c19_17 : p5kcCert.sepCell ⟨19, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c19_18 : p5kcCert.sepCell ⟨19, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c19_19 : p5kcCert.sepCell ⟨19, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c19_20 : p5kcCert.sepCell ⟨19, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c19_21 : p5kcCert.sepCell ⟨19, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c19_22 : p5kcCert.sepCell ⟨19, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c19_23 : p5kcCert.sepCell ⟨19, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row19 : p5kcCert.sepRow ⟨19, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c19_0, p5kcCert_c19_1, p5kcCert_c19_2, p5kcCert_c19_3, p5kcCert_c19_4, p5kcCert_c19_5, p5kcCert_c19_6, p5kcCert_c19_7, p5kcCert_c19_8, p5kcCert_c19_9, p5kcCert_c19_10, p5kcCert_c19_11, p5kcCert_c19_12, p5kcCert_c19_13, p5kcCert_c19_14, p5kcCert_c19_15, p5kcCert_c19_16, p5kcCert_c19_17, p5kcCert_c19_18, p5kcCert_c19_19, p5kcCert_c19_20, p5kcCert_c19_21, p5kcCert_c19_22, p5kcCert_c19_23]

theorem p5kcCert_tet19 : p5kcCert.tetRow ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c20_0 : p5kcCert.sepCell ⟨20, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

end P5KCzu

end GoldbergRevisited
