module

public import GoldbergFurther.P5KCm

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 14)

Part 14 of the separation check of `p5kcCert` (module `P5KC`): copies 5 to 5.
-/

namespace GoldbergRevisited

open Set

section P5KCn


theorem p5kcCert_c5_13 : p5kcCert.sepCell ⟨5, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c5_14 : p5kcCert.sepCell ⟨5, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c5_15 : p5kcCert.sepCell ⟨5, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c5_16 : p5kcCert.sepCell ⟨5, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c5_17 : p5kcCert.sepCell ⟨5, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c5_18 : p5kcCert.sepCell ⟨5, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c5_19 : p5kcCert.sepCell ⟨5, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c5_20 : p5kcCert.sepCell ⟨5, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c5_21 : p5kcCert.sepCell ⟨5, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c5_22 : p5kcCert.sepCell ⟨5, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c5_23 : p5kcCert.sepCell ⟨5, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row5 : p5kcCert.sepRow ⟨5, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c5_0, p5kcCert_c5_1, p5kcCert_c5_2, p5kcCert_c5_3, p5kcCert_c5_4, p5kcCert_c5_5, p5kcCert_c5_6, p5kcCert_c5_7, p5kcCert_c5_8, p5kcCert_c5_9, p5kcCert_c5_10, p5kcCert_c5_11, p5kcCert_c5_12, p5kcCert_c5_13, p5kcCert_c5_14, p5kcCert_c5_15, p5kcCert_c5_16, p5kcCert_c5_17, p5kcCert_c5_18, p5kcCert_c5_19, p5kcCert_c5_20, p5kcCert_c5_21, p5kcCert_c5_22, p5kcCert_c5_23]

end P5KCn

end GoldbergRevisited
