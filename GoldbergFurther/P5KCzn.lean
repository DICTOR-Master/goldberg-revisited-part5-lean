module

public import GoldbergFurther.P5KCzm

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 39)

Part 39 of the separation check of `p5kcCert` (module `P5KC`): copies 16 to 16.
-/

namespace GoldbergRevisited

open Set

section P5KCzn


theorem p5kcCert_c16_13 : p5kcCert.sepCell ⟨16, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c16_14 : p5kcCert.sepCell ⟨16, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c16_15 : p5kcCert.sepCell ⟨16, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c16_16 : p5kcCert.sepCell ⟨16, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c16_17 : p5kcCert.sepCell ⟨16, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c16_18 : p5kcCert.sepCell ⟨16, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c16_19 : p5kcCert.sepCell ⟨16, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c16_20 : p5kcCert.sepCell ⟨16, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c16_21 : p5kcCert.sepCell ⟨16, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c16_22 : p5kcCert.sepCell ⟨16, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c16_23 : p5kcCert.sepCell ⟨16, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row16 : p5kcCert.sepRow ⟨16, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c16_0, p5kcCert_c16_1, p5kcCert_c16_2, p5kcCert_c16_3, p5kcCert_c16_4, p5kcCert_c16_5, p5kcCert_c16_6, p5kcCert_c16_7, p5kcCert_c16_8, p5kcCert_c16_9, p5kcCert_c16_10, p5kcCert_c16_11, p5kcCert_c16_12, p5kcCert_c16_13, p5kcCert_c16_14, p5kcCert_c16_15, p5kcCert_c16_16, p5kcCert_c16_17, p5kcCert_c16_18, p5kcCert_c16_19, p5kcCert_c16_20, p5kcCert_c16_21, p5kcCert_c16_22, p5kcCert_c16_23]

end P5KCzn

end GoldbergRevisited
