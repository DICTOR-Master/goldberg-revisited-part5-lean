module

public import GoldbergFurther.P5KEp

@[expose] public section

/-!
# The further nine-faced space-filler 1026-135, a Dirichlet region of the group I4_132, fills space (part 17)

Part 17 of the separation check of `p5keCert` (module `P5KE`): copies 15 to 16.
-/

namespace GoldbergRevisited

open Set

section P5KEq


theorem p5keCert_c15_15 : p5keCert.sepCell ⟨15, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5keCert_c15_16 : p5keCert.sepCell ⟨15, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5keCert_c15_17 : p5keCert.sepCell ⟨15, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5keCert_c15_18 : p5keCert.sepCell ⟨15, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5keCert_c15_19 : p5keCert.sepCell ⟨15, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5keCert_c15_20 : p5keCert.sepCell ⟨15, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5keCert_c15_21 : p5keCert.sepCell ⟨15, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5keCert_c15_22 : p5keCert.sepCell ⟨15, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5keCert_c15_23 : p5keCert.sepCell ⟨15, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5keCert_row15 : p5keCert.sepRow ⟨15, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5keCert_c15_0, p5keCert_c15_1, p5keCert_c15_2, p5keCert_c15_3, p5keCert_c15_4, p5keCert_c15_5, p5keCert_c15_6, p5keCert_c15_7, p5keCert_c15_8, p5keCert_c15_9, p5keCert_c15_10, p5keCert_c15_11, p5keCert_c15_12, p5keCert_c15_13, p5keCert_c15_14, p5keCert_c15_15, p5keCert_c15_16, p5keCert_c15_17, p5keCert_c15_18, p5keCert_c15_19, p5keCert_c15_20, p5keCert_c15_21, p5keCert_c15_22, p5keCert_c15_23]

theorem p5keCert_tet15 : p5keCert.tetRow ⟨15, by decide⟩ = true := by decide +kernel

theorem p5keCert_c16_0 : p5keCert.sepCell ⟨16, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5keCert_c16_1 : p5keCert.sepCell ⟨16, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5keCert_c16_2 : p5keCert.sepCell ⟨16, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5keCert_c16_3 : p5keCert.sepCell ⟨16, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5keCert_c16_4 : p5keCert.sepCell ⟨16, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5keCert_c16_5 : p5keCert.sepCell ⟨16, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5keCert_c16_6 : p5keCert.sepCell ⟨16, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5keCert_c16_7 : p5keCert.sepCell ⟨16, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5keCert_c16_8 : p5keCert.sepCell ⟨16, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5keCert_c16_9 : p5keCert.sepCell ⟨16, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5keCert_c16_10 : p5keCert.sepCell ⟨16, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5keCert_c16_11 : p5keCert.sepCell ⟨16, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5keCert_c16_12 : p5keCert.sepCell ⟨16, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5keCert_c16_13 : p5keCert.sepCell ⟨16, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5keCert_c16_14 : p5keCert.sepCell ⟨16, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

end P5KEq

end GoldbergRevisited
