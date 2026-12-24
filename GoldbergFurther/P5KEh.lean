module

public import GoldbergFurther.P5KEg

@[expose] public section

/-!
# The further nine-faced space-filler 1026-135, a Dirichlet region of the group I4_132, fills space (part 8)

Part 8 of the separation check of `p5keCert` (module `P5KE`): copies 6 to 7.
-/

namespace GoldbergRevisited

open Set

section P5KEh


theorem p5keCert_c6_15 : p5keCert.sepCell ⟨6, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5keCert_c6_16 : p5keCert.sepCell ⟨6, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5keCert_c6_17 : p5keCert.sepCell ⟨6, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5keCert_c6_18 : p5keCert.sepCell ⟨6, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5keCert_c6_19 : p5keCert.sepCell ⟨6, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5keCert_c6_20 : p5keCert.sepCell ⟨6, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5keCert_c6_21 : p5keCert.sepCell ⟨6, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5keCert_c6_22 : p5keCert.sepCell ⟨6, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5keCert_c6_23 : p5keCert.sepCell ⟨6, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5keCert_row6 : p5keCert.sepRow ⟨6, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5keCert_c6_0, p5keCert_c6_1, p5keCert_c6_2, p5keCert_c6_3, p5keCert_c6_4, p5keCert_c6_5, p5keCert_c6_6, p5keCert_c6_7, p5keCert_c6_8, p5keCert_c6_9, p5keCert_c6_10, p5keCert_c6_11, p5keCert_c6_12, p5keCert_c6_13, p5keCert_c6_14, p5keCert_c6_15, p5keCert_c6_16, p5keCert_c6_17, p5keCert_c6_18, p5keCert_c6_19, p5keCert_c6_20, p5keCert_c6_21, p5keCert_c6_22, p5keCert_c6_23]

theorem p5keCert_tet6 : p5keCert.tetRow ⟨6, by decide⟩ = true := by decide +kernel

theorem p5keCert_c7_0 : p5keCert.sepCell ⟨7, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5keCert_c7_1 : p5keCert.sepCell ⟨7, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5keCert_c7_2 : p5keCert.sepCell ⟨7, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5keCert_c7_3 : p5keCert.sepCell ⟨7, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5keCert_c7_4 : p5keCert.sepCell ⟨7, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5keCert_c7_5 : p5keCert.sepCell ⟨7, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5keCert_c7_6 : p5keCert.sepCell ⟨7, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5keCert_c7_7 : p5keCert.sepCell ⟨7, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5keCert_c7_8 : p5keCert.sepCell ⟨7, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5keCert_c7_9 : p5keCert.sepCell ⟨7, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5keCert_c7_10 : p5keCert.sepCell ⟨7, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5keCert_c7_11 : p5keCert.sepCell ⟨7, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5keCert_c7_12 : p5keCert.sepCell ⟨7, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5keCert_c7_13 : p5keCert.sepCell ⟨7, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5keCert_c7_14 : p5keCert.sepCell ⟨7, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

end P5KEh

end GoldbergRevisited
