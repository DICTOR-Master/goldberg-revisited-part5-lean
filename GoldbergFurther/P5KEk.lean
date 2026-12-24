module

public import GoldbergFurther.P5KEj

@[expose] public section

/-!
# The further nine-faced space-filler 1026-135, a Dirichlet region of the group I4_132, fills space (part 11)

Part 11 of the separation check of `p5keCert` (module `P5KE`): copies 9 to 10.
-/

namespace GoldbergRevisited

open Set

section P5KEk


theorem p5keCert_c9_15 : p5keCert.sepCell ⟨9, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5keCert_c9_16 : p5keCert.sepCell ⟨9, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5keCert_c9_17 : p5keCert.sepCell ⟨9, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5keCert_c9_18 : p5keCert.sepCell ⟨9, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5keCert_c9_19 : p5keCert.sepCell ⟨9, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5keCert_c9_20 : p5keCert.sepCell ⟨9, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5keCert_c9_21 : p5keCert.sepCell ⟨9, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5keCert_c9_22 : p5keCert.sepCell ⟨9, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5keCert_c9_23 : p5keCert.sepCell ⟨9, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5keCert_row9 : p5keCert.sepRow ⟨9, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5keCert_c9_0, p5keCert_c9_1, p5keCert_c9_2, p5keCert_c9_3, p5keCert_c9_4, p5keCert_c9_5, p5keCert_c9_6, p5keCert_c9_7, p5keCert_c9_8, p5keCert_c9_9, p5keCert_c9_10, p5keCert_c9_11, p5keCert_c9_12, p5keCert_c9_13, p5keCert_c9_14, p5keCert_c9_15, p5keCert_c9_16, p5keCert_c9_17, p5keCert_c9_18, p5keCert_c9_19, p5keCert_c9_20, p5keCert_c9_21, p5keCert_c9_22, p5keCert_c9_23]

theorem p5keCert_tet9 : p5keCert.tetRow ⟨9, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_0 : p5keCert.sepCell ⟨10, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_1 : p5keCert.sepCell ⟨10, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_2 : p5keCert.sepCell ⟨10, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_3 : p5keCert.sepCell ⟨10, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_4 : p5keCert.sepCell ⟨10, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_5 : p5keCert.sepCell ⟨10, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_6 : p5keCert.sepCell ⟨10, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_7 : p5keCert.sepCell ⟨10, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_8 : p5keCert.sepCell ⟨10, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_9 : p5keCert.sepCell ⟨10, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_10 : p5keCert.sepCell ⟨10, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_11 : p5keCert.sepCell ⟨10, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_12 : p5keCert.sepCell ⟨10, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_13 : p5keCert.sepCell ⟨10, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_14 : p5keCert.sepCell ⟨10, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

end P5KEk

end GoldbergRevisited
