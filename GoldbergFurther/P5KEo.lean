module

public import GoldbergFurther.P5KEn

@[expose] public section

/-!
# The further nine-faced space-filler 1026-135, a Dirichlet region of the group I4_132, fills space (part 15)

Part 15 of the separation check of `p5keCert` (module `P5KE`): copies 13 to 14.
-/

namespace GoldbergRevisited

open Set

section P5KEo


theorem p5keCert_c13_15 : p5keCert.sepCell ⟨13, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5keCert_c13_16 : p5keCert.sepCell ⟨13, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5keCert_c13_17 : p5keCert.sepCell ⟨13, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5keCert_c13_18 : p5keCert.sepCell ⟨13, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5keCert_c13_19 : p5keCert.sepCell ⟨13, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5keCert_c13_20 : p5keCert.sepCell ⟨13, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5keCert_c13_21 : p5keCert.sepCell ⟨13, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5keCert_c13_22 : p5keCert.sepCell ⟨13, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5keCert_c13_23 : p5keCert.sepCell ⟨13, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5keCert_row13 : p5keCert.sepRow ⟨13, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5keCert_c13_0, p5keCert_c13_1, p5keCert_c13_2, p5keCert_c13_3, p5keCert_c13_4, p5keCert_c13_5, p5keCert_c13_6, p5keCert_c13_7, p5keCert_c13_8, p5keCert_c13_9, p5keCert_c13_10, p5keCert_c13_11, p5keCert_c13_12, p5keCert_c13_13, p5keCert_c13_14, p5keCert_c13_15, p5keCert_c13_16, p5keCert_c13_17, p5keCert_c13_18, p5keCert_c13_19, p5keCert_c13_20, p5keCert_c13_21, p5keCert_c13_22, p5keCert_c13_23]

theorem p5keCert_tet13 : p5keCert.tetRow ⟨13, by decide⟩ = true := by decide +kernel

theorem p5keCert_c14_0 : p5keCert.sepCell ⟨14, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5keCert_c14_1 : p5keCert.sepCell ⟨14, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5keCert_c14_2 : p5keCert.sepCell ⟨14, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5keCert_c14_3 : p5keCert.sepCell ⟨14, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5keCert_c14_4 : p5keCert.sepCell ⟨14, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5keCert_c14_5 : p5keCert.sepCell ⟨14, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5keCert_c14_6 : p5keCert.sepCell ⟨14, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5keCert_c14_7 : p5keCert.sepCell ⟨14, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5keCert_c14_8 : p5keCert.sepCell ⟨14, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5keCert_c14_9 : p5keCert.sepCell ⟨14, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5keCert_c14_10 : p5keCert.sepCell ⟨14, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5keCert_c14_11 : p5keCert.sepCell ⟨14, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5keCert_c14_12 : p5keCert.sepCell ⟨14, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5keCert_c14_13 : p5keCert.sepCell ⟨14, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5keCert_c14_14 : p5keCert.sepCell ⟨14, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

end P5KEo

end GoldbergRevisited
