module

public import GoldbergFurther.P5KCk

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 12)

Part 12 of the separation check of `p5kcCert` (module `P5KC`): copies 4 to 5.
-/

namespace GoldbergRevisited

open Set

section P5KCl


theorem p5kcCert_c4_16 : p5kcCert.sepCell ⟨4, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c4_17 : p5kcCert.sepCell ⟨4, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c4_18 : p5kcCert.sepCell ⟨4, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c4_19 : p5kcCert.sepCell ⟨4, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c4_20 : p5kcCert.sepCell ⟨4, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c4_21 : p5kcCert.sepCell ⟨4, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c4_22 : p5kcCert.sepCell ⟨4, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c4_23 : p5kcCert.sepCell ⟨4, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row4 : p5kcCert.sepRow ⟨4, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c4_0, p5kcCert_c4_1, p5kcCert_c4_2, p5kcCert_c4_3, p5kcCert_c4_4, p5kcCert_c4_5, p5kcCert_c4_6, p5kcCert_c4_7, p5kcCert_c4_8, p5kcCert_c4_9, p5kcCert_c4_10, p5kcCert_c4_11, p5kcCert_c4_12, p5kcCert_c4_13, p5kcCert_c4_14, p5kcCert_c4_15, p5kcCert_c4_16, p5kcCert_c4_17, p5kcCert_c4_18, p5kcCert_c4_19, p5kcCert_c4_20, p5kcCert_c4_21, p5kcCert_c4_22, p5kcCert_c4_23]

theorem p5kcCert_tet4 : p5kcCert.tetRow ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c5_0 : p5kcCert.sepCell ⟨5, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c5_1 : p5kcCert.sepCell ⟨5, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end P5KCl

end GoldbergRevisited
