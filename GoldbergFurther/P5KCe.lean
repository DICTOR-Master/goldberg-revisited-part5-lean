module

public import GoldbergFurther.P5KCd

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 5)

Part 5 of the separation check of `p5kcCert` (module `P5KC`): copies 1 to 1.
-/

namespace GoldbergRevisited

open Set

section P5KCe


theorem p5kcCert_c1_14 : p5kcCert.sepCell ⟨1, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c1_15 : p5kcCert.sepCell ⟨1, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c1_16 : p5kcCert.sepCell ⟨1, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c1_17 : p5kcCert.sepCell ⟨1, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c1_18 : p5kcCert.sepCell ⟨1, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c1_19 : p5kcCert.sepCell ⟨1, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c1_20 : p5kcCert.sepCell ⟨1, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c1_21 : p5kcCert.sepCell ⟨1, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c1_22 : p5kcCert.sepCell ⟨1, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c1_23 : p5kcCert.sepCell ⟨1, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row1 : p5kcCert.sepRow ⟨1, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c1_0, p5kcCert_c1_1, p5kcCert_c1_2, p5kcCert_c1_3, p5kcCert_c1_4, p5kcCert_c1_5, p5kcCert_c1_6, p5kcCert_c1_7, p5kcCert_c1_8, p5kcCert_c1_9, p5kcCert_c1_10, p5kcCert_c1_11, p5kcCert_c1_12, p5kcCert_c1_13, p5kcCert_c1_14, p5kcCert_c1_15, p5kcCert_c1_16, p5kcCert_c1_17, p5kcCert_c1_18, p5kcCert_c1_19, p5kcCert_c1_20, p5kcCert_c1_21, p5kcCert_c1_22, p5kcCert_c1_23]

theorem p5kcCert_tet1 : p5kcCert.tetRow ⟨1, by decide⟩ = true := by decide +kernel

end P5KCe

end GoldbergRevisited
