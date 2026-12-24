module

public import GoldbergFurther.P5KEc

@[expose] public section

/-!
# The further nine-faced space-filler 1026-135, a Dirichlet region of the group I4_132, fills space (part 4)

Part 4 of the separation check of `p5keCert` (module `P5KE`): copies 2 to 3.
-/

namespace GoldbergRevisited

open Set

section P5KEd


theorem p5keCert_c2_15 : p5keCert.sepCell ⟨2, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5keCert_c2_16 : p5keCert.sepCell ⟨2, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5keCert_c2_17 : p5keCert.sepCell ⟨2, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5keCert_c2_18 : p5keCert.sepCell ⟨2, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5keCert_c2_19 : p5keCert.sepCell ⟨2, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5keCert_c2_20 : p5keCert.sepCell ⟨2, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5keCert_c2_21 : p5keCert.sepCell ⟨2, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5keCert_c2_22 : p5keCert.sepCell ⟨2, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5keCert_c2_23 : p5keCert.sepCell ⟨2, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5keCert_row2 : p5keCert.sepRow ⟨2, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5keCert_c2_0, p5keCert_c2_1, p5keCert_c2_2, p5keCert_c2_3, p5keCert_c2_4, p5keCert_c2_5, p5keCert_c2_6, p5keCert_c2_7, p5keCert_c2_8, p5keCert_c2_9, p5keCert_c2_10, p5keCert_c2_11, p5keCert_c2_12, p5keCert_c2_13, p5keCert_c2_14, p5keCert_c2_15, p5keCert_c2_16, p5keCert_c2_17, p5keCert_c2_18, p5keCert_c2_19, p5keCert_c2_20, p5keCert_c2_21, p5keCert_c2_22, p5keCert_c2_23]

theorem p5keCert_tet2 : p5keCert.tetRow ⟨2, by decide⟩ = true := by decide +kernel

theorem p5keCert_c3_0 : p5keCert.sepCell ⟨3, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5keCert_c3_1 : p5keCert.sepCell ⟨3, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5keCert_c3_2 : p5keCert.sepCell ⟨3, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5keCert_c3_3 : p5keCert.sepCell ⟨3, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5keCert_c3_4 : p5keCert.sepCell ⟨3, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5keCert_c3_5 : p5keCert.sepCell ⟨3, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5keCert_c3_6 : p5keCert.sepCell ⟨3, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5keCert_c3_7 : p5keCert.sepCell ⟨3, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5keCert_c3_8 : p5keCert.sepCell ⟨3, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5keCert_c3_9 : p5keCert.sepCell ⟨3, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5keCert_c3_10 : p5keCert.sepCell ⟨3, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5keCert_c3_11 : p5keCert.sepCell ⟨3, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5keCert_c3_12 : p5keCert.sepCell ⟨3, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5keCert_c3_13 : p5keCert.sepCell ⟨3, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5keCert_c3_14 : p5keCert.sepCell ⟨3, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

end P5KEd

end GoldbergRevisited
