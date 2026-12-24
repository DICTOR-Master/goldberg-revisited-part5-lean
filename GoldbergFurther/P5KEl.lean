module

public import GoldbergFurther.P5KEk

@[expose] public section

/-!
# The further nine-faced space-filler 1026-135, a Dirichlet region of the group I4_132, fills space (part 12)

Part 12 of the separation check of `p5keCert` (module `P5KE`): copies 10 to 11.
-/

namespace GoldbergRevisited

open Set

section P5KEl


theorem p5keCert_c10_15 : p5keCert.sepCell ⟨10, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_16 : p5keCert.sepCell ⟨10, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_17 : p5keCert.sepCell ⟨10, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_18 : p5keCert.sepCell ⟨10, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_19 : p5keCert.sepCell ⟨10, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_20 : p5keCert.sepCell ⟨10, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_21 : p5keCert.sepCell ⟨10, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_22 : p5keCert.sepCell ⟨10, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5keCert_c10_23 : p5keCert.sepCell ⟨10, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5keCert_row10 : p5keCert.sepRow ⟨10, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5keCert_c10_0, p5keCert_c10_1, p5keCert_c10_2, p5keCert_c10_3, p5keCert_c10_4, p5keCert_c10_5, p5keCert_c10_6, p5keCert_c10_7, p5keCert_c10_8, p5keCert_c10_9, p5keCert_c10_10, p5keCert_c10_11, p5keCert_c10_12, p5keCert_c10_13, p5keCert_c10_14, p5keCert_c10_15, p5keCert_c10_16, p5keCert_c10_17, p5keCert_c10_18, p5keCert_c10_19, p5keCert_c10_20, p5keCert_c10_21, p5keCert_c10_22, p5keCert_c10_23]

theorem p5keCert_tet10 : p5keCert.tetRow ⟨10, by decide⟩ = true := by decide +kernel

theorem p5keCert_c11_0 : p5keCert.sepCell ⟨11, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5keCert_c11_1 : p5keCert.sepCell ⟨11, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5keCert_c11_2 : p5keCert.sepCell ⟨11, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5keCert_c11_3 : p5keCert.sepCell ⟨11, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5keCert_c11_4 : p5keCert.sepCell ⟨11, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5keCert_c11_5 : p5keCert.sepCell ⟨11, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5keCert_c11_6 : p5keCert.sepCell ⟨11, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5keCert_c11_7 : p5keCert.sepCell ⟨11, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5keCert_c11_8 : p5keCert.sepCell ⟨11, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5keCert_c11_9 : p5keCert.sepCell ⟨11, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5keCert_c11_10 : p5keCert.sepCell ⟨11, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5keCert_c11_11 : p5keCert.sepCell ⟨11, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5keCert_c11_12 : p5keCert.sepCell ⟨11, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5keCert_c11_13 : p5keCert.sepCell ⟨11, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5keCert_c11_14 : p5keCert.sepCell ⟨11, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

end P5KEl

end GoldbergRevisited
