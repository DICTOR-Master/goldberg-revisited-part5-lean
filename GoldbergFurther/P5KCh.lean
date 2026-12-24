module

public import GoldbergFurther.P5KCg

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 8)

Part 8 of the separation check of `p5kcCert` (module `P5KC`): copies 2 to 3.
-/

namespace GoldbergRevisited

open Set

section P5KCh


theorem p5kcCert_c2_22 : p5kcCert.sepCell ⟨2, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c2_23 : p5kcCert.sepCell ⟨2, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row2 : p5kcCert.sepRow ⟨2, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c2_0, p5kcCert_c2_1, p5kcCert_c2_2, p5kcCert_c2_3, p5kcCert_c2_4, p5kcCert_c2_5, p5kcCert_c2_6, p5kcCert_c2_7, p5kcCert_c2_8, p5kcCert_c2_9, p5kcCert_c2_10, p5kcCert_c2_11, p5kcCert_c2_12, p5kcCert_c2_13, p5kcCert_c2_14, p5kcCert_c2_15, p5kcCert_c2_16, p5kcCert_c2_17, p5kcCert_c2_18, p5kcCert_c2_19, p5kcCert_c2_20, p5kcCert_c2_21, p5kcCert_c2_22, p5kcCert_c2_23]

theorem p5kcCert_tet2 : p5kcCert.tetRow ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c3_0 : p5kcCert.sepCell ⟨3, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c3_1 : p5kcCert.sepCell ⟨3, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c3_2 : p5kcCert.sepCell ⟨3, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c3_3 : p5kcCert.sepCell ⟨3, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c3_4 : p5kcCert.sepCell ⟨3, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c3_5 : p5kcCert.sepCell ⟨3, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c3_6 : p5kcCert.sepCell ⟨3, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c3_7 : p5kcCert.sepCell ⟨3, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

end P5KCh

end GoldbergRevisited
