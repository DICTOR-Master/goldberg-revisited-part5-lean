module

public import GoldbergFurther.P5KEe

@[expose] public section

/-!
# The further nine-faced space-filler 1026-135, a Dirichlet region of the group I4_132, fills space (part 6)

Part 6 of the separation check of `p5keCert` (module `P5KE`): copies 4 to 5.
-/

namespace GoldbergRevisited

open Set

section P5KEf


theorem p5keCert_c4_15 : p5keCert.sepCell ⟨4, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5keCert_c4_16 : p5keCert.sepCell ⟨4, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5keCert_c4_17 : p5keCert.sepCell ⟨4, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5keCert_c4_18 : p5keCert.sepCell ⟨4, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5keCert_c4_19 : p5keCert.sepCell ⟨4, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5keCert_c4_20 : p5keCert.sepCell ⟨4, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5keCert_c4_21 : p5keCert.sepCell ⟨4, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5keCert_c4_22 : p5keCert.sepCell ⟨4, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5keCert_c4_23 : p5keCert.sepCell ⟨4, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5keCert_row4 : p5keCert.sepRow ⟨4, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5keCert_c4_0, p5keCert_c4_1, p5keCert_c4_2, p5keCert_c4_3, p5keCert_c4_4, p5keCert_c4_5, p5keCert_c4_6, p5keCert_c4_7, p5keCert_c4_8, p5keCert_c4_9, p5keCert_c4_10, p5keCert_c4_11, p5keCert_c4_12, p5keCert_c4_13, p5keCert_c4_14, p5keCert_c4_15, p5keCert_c4_16, p5keCert_c4_17, p5keCert_c4_18, p5keCert_c4_19, p5keCert_c4_20, p5keCert_c4_21, p5keCert_c4_22, p5keCert_c4_23]

theorem p5keCert_tet4 : p5keCert.tetRow ⟨4, by decide⟩ = true := by decide +kernel

theorem p5keCert_c5_0 : p5keCert.sepCell ⟨5, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5keCert_c5_1 : p5keCert.sepCell ⟨5, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5keCert_c5_2 : p5keCert.sepCell ⟨5, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5keCert_c5_3 : p5keCert.sepCell ⟨5, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5keCert_c5_4 : p5keCert.sepCell ⟨5, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5keCert_c5_5 : p5keCert.sepCell ⟨5, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5keCert_c5_6 : p5keCert.sepCell ⟨5, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5keCert_c5_7 : p5keCert.sepCell ⟨5, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5keCert_c5_8 : p5keCert.sepCell ⟨5, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5keCert_c5_9 : p5keCert.sepCell ⟨5, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5keCert_c5_10 : p5keCert.sepCell ⟨5, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5keCert_c5_11 : p5keCert.sepCell ⟨5, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5keCert_c5_12 : p5keCert.sepCell ⟨5, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5keCert_c5_13 : p5keCert.sepCell ⟨5, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5keCert_c5_14 : p5keCert.sepCell ⟨5, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

end P5KEf

end GoldbergRevisited
