module

public import GoldbergFurther.P5KCb

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 3)

Part 3 of the separation check of `p5kcCert` (module `P5KC`): copies 0 to 1.
-/

namespace GoldbergRevisited

open Set

section P5KCc


theorem p5kcCert_c0_17 : p5kcCert.sepCell ⟨0, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c0_18 : p5kcCert.sepCell ⟨0, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c0_19 : p5kcCert.sepCell ⟨0, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c0_20 : p5kcCert.sepCell ⟨0, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c0_21 : p5kcCert.sepCell ⟨0, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c0_22 : p5kcCert.sepCell ⟨0, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c0_23 : p5kcCert.sepCell ⟨0, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row0 : p5kcCert.sepRow ⟨0, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c0_0, p5kcCert_c0_1, p5kcCert_c0_2, p5kcCert_c0_3, p5kcCert_c0_4, p5kcCert_c0_5, p5kcCert_c0_6, p5kcCert_c0_7, p5kcCert_c0_8, p5kcCert_c0_9, p5kcCert_c0_10, p5kcCert_c0_11, p5kcCert_c0_12, p5kcCert_c0_13, p5kcCert_c0_14, p5kcCert_c0_15, p5kcCert_c0_16, p5kcCert_c0_17, p5kcCert_c0_18, p5kcCert_c0_19, p5kcCert_c0_20, p5kcCert_c0_21, p5kcCert_c0_22, p5kcCert_c0_23]

theorem p5kcCert_tet0 : p5kcCert.tetRow ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c1_0 : p5kcCert.sepCell ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c1_1 : p5kcCert.sepCell ⟨1, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c1_2 : p5kcCert.sepCell ⟨1, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

end P5KCc

end GoldbergRevisited
