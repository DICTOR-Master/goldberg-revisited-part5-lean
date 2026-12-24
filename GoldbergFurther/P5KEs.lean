module

public import GoldbergFurther.P5KEr

@[expose] public section

/-!
# The further nine-faced space-filler 1026-135, a Dirichlet region of the group I4_132, fills space (part 19)

Part 19 of the separation check of `p5keCert` (module `P5KE`): copies 17 to 18.
-/

namespace GoldbergRevisited

open Set

section P5KEs


theorem p5keCert_c17_15 : p5keCert.sepCell ⟨17, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5keCert_c17_16 : p5keCert.sepCell ⟨17, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5keCert_c17_17 : p5keCert.sepCell ⟨17, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5keCert_c17_18 : p5keCert.sepCell ⟨17, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5keCert_c17_19 : p5keCert.sepCell ⟨17, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5keCert_c17_20 : p5keCert.sepCell ⟨17, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5keCert_c17_21 : p5keCert.sepCell ⟨17, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5keCert_c17_22 : p5keCert.sepCell ⟨17, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5keCert_c17_23 : p5keCert.sepCell ⟨17, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5keCert_row17 : p5keCert.sepRow ⟨17, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5keCert_c17_0, p5keCert_c17_1, p5keCert_c17_2, p5keCert_c17_3, p5keCert_c17_4, p5keCert_c17_5, p5keCert_c17_6, p5keCert_c17_7, p5keCert_c17_8, p5keCert_c17_9, p5keCert_c17_10, p5keCert_c17_11, p5keCert_c17_12, p5keCert_c17_13, p5keCert_c17_14, p5keCert_c17_15, p5keCert_c17_16, p5keCert_c17_17, p5keCert_c17_18, p5keCert_c17_19, p5keCert_c17_20, p5keCert_c17_21, p5keCert_c17_22, p5keCert_c17_23]

theorem p5keCert_tet17 : p5keCert.tetRow ⟨17, by decide⟩ = true := by decide +kernel

theorem p5keCert_c18_0 : p5keCert.sepCell ⟨18, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5keCert_c18_1 : p5keCert.sepCell ⟨18, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5keCert_c18_2 : p5keCert.sepCell ⟨18, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5keCert_c18_3 : p5keCert.sepCell ⟨18, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5keCert_c18_4 : p5keCert.sepCell ⟨18, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5keCert_c18_5 : p5keCert.sepCell ⟨18, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5keCert_c18_6 : p5keCert.sepCell ⟨18, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5keCert_c18_7 : p5keCert.sepCell ⟨18, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5keCert_c18_8 : p5keCert.sepCell ⟨18, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5keCert_c18_9 : p5keCert.sepCell ⟨18, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5keCert_c18_10 : p5keCert.sepCell ⟨18, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5keCert_c18_11 : p5keCert.sepCell ⟨18, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5keCert_c18_12 : p5keCert.sepCell ⟨18, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5keCert_c18_13 : p5keCert.sepCell ⟨18, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5keCert_c18_14 : p5keCert.sepCell ⟨18, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

end P5KEs

end GoldbergRevisited
