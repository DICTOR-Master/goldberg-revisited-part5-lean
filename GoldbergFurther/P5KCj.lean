module

public import GoldbergFurther.P5KCi

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 10)

Part 10 of the separation check of `p5kcCert` (module `P5KC`): copies 3 to 4.
-/

namespace GoldbergRevisited

open Set

section P5KCj


theorem p5kcCert_c3_19 : p5kcCert.sepCell ⟨3, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c3_20 : p5kcCert.sepCell ⟨3, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c3_21 : p5kcCert.sepCell ⟨3, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c3_22 : p5kcCert.sepCell ⟨3, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c3_23 : p5kcCert.sepCell ⟨3, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row3 : p5kcCert.sepRow ⟨3, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c3_0, p5kcCert_c3_1, p5kcCert_c3_2, p5kcCert_c3_3, p5kcCert_c3_4, p5kcCert_c3_5, p5kcCert_c3_6, p5kcCert_c3_7, p5kcCert_c3_8, p5kcCert_c3_9, p5kcCert_c3_10, p5kcCert_c3_11, p5kcCert_c3_12, p5kcCert_c3_13, p5kcCert_c3_14, p5kcCert_c3_15, p5kcCert_c3_16, p5kcCert_c3_17, p5kcCert_c3_18, p5kcCert_c3_19, p5kcCert_c3_20, p5kcCert_c3_21, p5kcCert_c3_22, p5kcCert_c3_23]

theorem p5kcCert_tet3 : p5kcCert.tetRow ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c4_0 : p5kcCert.sepCell ⟨4, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c4_1 : p5kcCert.sepCell ⟨4, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c4_2 : p5kcCert.sepCell ⟨4, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c4_3 : p5kcCert.sepCell ⟨4, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c4_4 : p5kcCert.sepCell ⟨4, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

end P5KCj

end GoldbergRevisited
