module

public import GoldbergFurther.P5KEw

@[expose] public section

/-!
# The further nine-faced space-filler 1026-135, a Dirichlet region of the group I4_132, fills space (part 24)

Part 24 of the separation check of `p5keCert` (module `P5KE`): copies 22 to 23.
-/

namespace GoldbergRevisited

open Set

section P5KEx


theorem p5keCert_c22_15 : p5keCert.sepCell ⟨22, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5keCert_c22_16 : p5keCert.sepCell ⟨22, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5keCert_c22_17 : p5keCert.sepCell ⟨22, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5keCert_c22_18 : p5keCert.sepCell ⟨22, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5keCert_c22_19 : p5keCert.sepCell ⟨22, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5keCert_c22_20 : p5keCert.sepCell ⟨22, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5keCert_c22_21 : p5keCert.sepCell ⟨22, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5keCert_c22_22 : p5keCert.sepCell ⟨22, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5keCert_c22_23 : p5keCert.sepCell ⟨22, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5keCert_row22 : p5keCert.sepRow ⟨22, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5keCert_c22_0, p5keCert_c22_1, p5keCert_c22_2, p5keCert_c22_3, p5keCert_c22_4, p5keCert_c22_5, p5keCert_c22_6, p5keCert_c22_7, p5keCert_c22_8, p5keCert_c22_9, p5keCert_c22_10, p5keCert_c22_11, p5keCert_c22_12, p5keCert_c22_13, p5keCert_c22_14, p5keCert_c22_15, p5keCert_c22_16, p5keCert_c22_17, p5keCert_c22_18, p5keCert_c22_19, p5keCert_c22_20, p5keCert_c22_21, p5keCert_c22_22, p5keCert_c22_23]

theorem p5keCert_tet22 : p5keCert.tetRow ⟨22, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_0 : p5keCert.sepCell ⟨23, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_1 : p5keCert.sepCell ⟨23, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_2 : p5keCert.sepCell ⟨23, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_3 : p5keCert.sepCell ⟨23, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_4 : p5keCert.sepCell ⟨23, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_5 : p5keCert.sepCell ⟨23, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_6 : p5keCert.sepCell ⟨23, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_7 : p5keCert.sepCell ⟨23, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_8 : p5keCert.sepCell ⟨23, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_9 : p5keCert.sepCell ⟨23, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_10 : p5keCert.sepCell ⟨23, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_11 : p5keCert.sepCell ⟨23, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_12 : p5keCert.sepCell ⟨23, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_13 : p5keCert.sepCell ⟨23, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_14 : p5keCert.sepCell ⟨23, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

end P5KEx

end GoldbergRevisited
