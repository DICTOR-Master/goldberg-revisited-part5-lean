module

public import GoldbergFurther.P5KDb

@[expose] public section

/-!
# The further nine-faced space-filler 36-143, a Dirichlet region of the group I-43d, fills space (part 3)

Part 3 of the separation check of `p5kdCert` (module `P5KD`): copies 4 to 8.
-/

namespace GoldbergRevisited

open Set

section P5KDc


theorem p5kdCert_tet4 : p5kdCert.tetRow ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_0 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_1 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_2 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_3 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_4 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_5 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_6 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_7 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_8 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_9 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_10 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_11 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_12 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_13 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_14 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_15 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_16 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_17 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_18 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_19 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_20 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_21 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_22 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c5_23 : p5kdCert.sepCell ⟨5, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row5 : p5kdCert.sepRow ⟨5, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c5_0, p5kdCert_c5_1, p5kdCert_c5_2, p5kdCert_c5_3, p5kdCert_c5_4, p5kdCert_c5_5, p5kdCert_c5_6, p5kdCert_c5_7, p5kdCert_c5_8, p5kdCert_c5_9, p5kdCert_c5_10, p5kdCert_c5_11, p5kdCert_c5_12, p5kdCert_c5_13, p5kdCert_c5_14, p5kdCert_c5_15, p5kdCert_c5_16, p5kdCert_c5_17, p5kdCert_c5_18, p5kdCert_c5_19, p5kdCert_c5_20, p5kdCert_c5_21, p5kdCert_c5_22, p5kdCert_c5_23]

theorem p5kdCert_tet5 : p5kdCert.tetRow ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_0 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_1 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_2 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_3 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_4 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_5 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_6 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_7 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_8 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_9 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_10 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_11 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_12 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_13 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_14 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_15 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_16 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_17 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_18 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_19 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_20 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_21 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_22 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c6_23 : p5kdCert.sepCell ⟨6, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row6 : p5kdCert.sepRow ⟨6, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c6_0, p5kdCert_c6_1, p5kdCert_c6_2, p5kdCert_c6_3, p5kdCert_c6_4, p5kdCert_c6_5, p5kdCert_c6_6, p5kdCert_c6_7, p5kdCert_c6_8, p5kdCert_c6_9, p5kdCert_c6_10, p5kdCert_c6_11, p5kdCert_c6_12, p5kdCert_c6_13, p5kdCert_c6_14, p5kdCert_c6_15, p5kdCert_c6_16, p5kdCert_c6_17, p5kdCert_c6_18, p5kdCert_c6_19, p5kdCert_c6_20, p5kdCert_c6_21, p5kdCert_c6_22, p5kdCert_c6_23]

theorem p5kdCert_tet6 : p5kdCert.tetRow ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_0 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_1 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_2 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_3 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_4 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_5 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_6 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_7 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_8 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_9 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_10 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_11 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_12 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_13 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_14 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_15 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_16 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_17 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_18 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_19 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_20 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_21 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_22 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c7_23 : p5kdCert.sepCell ⟨7, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row7 : p5kdCert.sepRow ⟨7, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c7_0, p5kdCert_c7_1, p5kdCert_c7_2, p5kdCert_c7_3, p5kdCert_c7_4, p5kdCert_c7_5, p5kdCert_c7_6, p5kdCert_c7_7, p5kdCert_c7_8, p5kdCert_c7_9, p5kdCert_c7_10, p5kdCert_c7_11, p5kdCert_c7_12, p5kdCert_c7_13, p5kdCert_c7_14, p5kdCert_c7_15, p5kdCert_c7_16, p5kdCert_c7_17, p5kdCert_c7_18, p5kdCert_c7_19, p5kdCert_c7_20, p5kdCert_c7_21, p5kdCert_c7_22, p5kdCert_c7_23]

theorem p5kdCert_tet7 : p5kdCert.tetRow ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_0 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c8_1 : p5kdCert.sepCell ⟨8, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end P5KDc

end GoldbergRevisited
