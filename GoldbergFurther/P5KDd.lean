module

public import GoldbergFurther.P5KDc

@[expose] public section

/-!
# The further nine-faced space-filler 36-143, a Dirichlet region of the group I-43d, fills space (part 4)

Part 4 of the separation check of `p5kdCert` (module `P5KD`): copies 8 to 11.
-/

namespace GoldbergRevisited

open Set

section P5KDd


theorem p5kdCert_c8_2 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_3 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_4 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_5 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_6 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_7 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_8 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_9 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_10 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_11 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_12 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_13 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_14 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_15 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_16 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_17 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_18 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_19 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_20 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_21 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_22 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_23 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row8 : p5kdCert.sepRow ⟨8, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c8_0, p5kdCert_c8_1, p5kdCert_c8_2, p5kdCert_c8_3, p5kdCert_c8_4, p5kdCert_c8_5, p5kdCert_c8_6, p5kdCert_c8_7, p5kdCert_c8_8, p5kdCert_c8_9, p5kdCert_c8_10, p5kdCert_c8_11, p5kdCert_c8_12, p5kdCert_c8_13, p5kdCert_c8_14, p5kdCert_c8_15, p5kdCert_c8_16, p5kdCert_c8_17, p5kdCert_c8_18, p5kdCert_c8_19, p5kdCert_c8_20, p5kdCert_c8_21, p5kdCert_c8_22, p5kdCert_c8_23]

theorem p5kdCert_tet8 : p5kdCert.tetRow ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_0 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_1 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_2 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_3 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_4 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_5 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_6 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_7 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_8 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_9 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_10 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_11 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_12 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_13 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_14 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_15 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_16 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_17 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_18 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_19 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_20 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_21 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_22 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c9_23 : p5kdCert.sepCell ⟨9, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row9 : p5kdCert.sepRow ⟨9, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c9_0, p5kdCert_c9_1, p5kdCert_c9_2, p5kdCert_c9_3, p5kdCert_c9_4, p5kdCert_c9_5, p5kdCert_c9_6, p5kdCert_c9_7, p5kdCert_c9_8, p5kdCert_c9_9, p5kdCert_c9_10, p5kdCert_c9_11, p5kdCert_c9_12, p5kdCert_c9_13, p5kdCert_c9_14, p5kdCert_c9_15, p5kdCert_c9_16, p5kdCert_c9_17, p5kdCert_c9_18, p5kdCert_c9_19, p5kdCert_c9_20, p5kdCert_c9_21, p5kdCert_c9_22, p5kdCert_c9_23]

theorem p5kdCert_tet9 : p5kdCert.tetRow ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_0 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_1 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_2 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_3 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_4 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_5 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_6 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_7 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_8 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_9 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_10 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_11 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_12 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_13 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_14 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_15 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_16 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_17 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_18 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_19 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_20 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_21 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_22 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c10_23 : p5kdCert.sepCell ⟨10, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row10 : p5kdCert.sepRow ⟨10, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c10_0, p5kdCert_c10_1, p5kdCert_c10_2, p5kdCert_c10_3, p5kdCert_c10_4, p5kdCert_c10_5, p5kdCert_c10_6, p5kdCert_c10_7, p5kdCert_c10_8, p5kdCert_c10_9, p5kdCert_c10_10, p5kdCert_c10_11, p5kdCert_c10_12, p5kdCert_c10_13, p5kdCert_c10_14, p5kdCert_c10_15, p5kdCert_c10_16, p5kdCert_c10_17, p5kdCert_c10_18, p5kdCert_c10_19, p5kdCert_c10_20, p5kdCert_c10_21, p5kdCert_c10_22, p5kdCert_c10_23]

theorem p5kdCert_tet10 : p5kdCert.tetRow ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_0 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_1 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_2 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_3 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_4 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

end P5KDd

end GoldbergRevisited
