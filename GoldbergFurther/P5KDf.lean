module

public import GoldbergFurther.P5KDe

@[expose] public section

/-!
# The further nine-faced space-filler 36-143, a Dirichlet region of the group I-43d, fills space (part 6)

Part 6 of the separation check of `p5kdCert` (module `P5KD`): copies 14 to 17.
-/

namespace GoldbergRevisited

open Set

section P5KDf


theorem p5kdCert_c14_8 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_9 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_10 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_11 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_12 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_13 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_14 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_15 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_16 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_17 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_18 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_19 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_20 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_21 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_22 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_23 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row14 : p5kdCert.sepRow ⟨14, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c14_0, p5kdCert_c14_1, p5kdCert_c14_2, p5kdCert_c14_3, p5kdCert_c14_4, p5kdCert_c14_5, p5kdCert_c14_6, p5kdCert_c14_7, p5kdCert_c14_8, p5kdCert_c14_9, p5kdCert_c14_10, p5kdCert_c14_11, p5kdCert_c14_12, p5kdCert_c14_13, p5kdCert_c14_14, p5kdCert_c14_15, p5kdCert_c14_16, p5kdCert_c14_17, p5kdCert_c14_18, p5kdCert_c14_19, p5kdCert_c14_20, p5kdCert_c14_21, p5kdCert_c14_22, p5kdCert_c14_23]

theorem p5kdCert_tet14 : p5kdCert.tetRow ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_0 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_1 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_2 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_3 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_4 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_5 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_6 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_7 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_8 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_9 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_10 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_11 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_12 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_13 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_14 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_15 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_16 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_17 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_18 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_19 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_20 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_21 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_22 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c15_23 : p5kdCert.sepCell ⟨15, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row15 : p5kdCert.sepRow ⟨15, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c15_0, p5kdCert_c15_1, p5kdCert_c15_2, p5kdCert_c15_3, p5kdCert_c15_4, p5kdCert_c15_5, p5kdCert_c15_6, p5kdCert_c15_7, p5kdCert_c15_8, p5kdCert_c15_9, p5kdCert_c15_10, p5kdCert_c15_11, p5kdCert_c15_12, p5kdCert_c15_13, p5kdCert_c15_14, p5kdCert_c15_15, p5kdCert_c15_16, p5kdCert_c15_17, p5kdCert_c15_18, p5kdCert_c15_19, p5kdCert_c15_20, p5kdCert_c15_21, p5kdCert_c15_22, p5kdCert_c15_23]

theorem p5kdCert_tet15 : p5kdCert.tetRow ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_0 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_1 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_2 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_3 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_4 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_5 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_6 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_7 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_8 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_9 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_10 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_11 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_12 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_13 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_14 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_15 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_16 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_17 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_18 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_19 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_20 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_21 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_22 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c16_23 : p5kdCert.sepCell ⟨16, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row16 : p5kdCert.sepRow ⟨16, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c16_0, p5kdCert_c16_1, p5kdCert_c16_2, p5kdCert_c16_3, p5kdCert_c16_4, p5kdCert_c16_5, p5kdCert_c16_6, p5kdCert_c16_7, p5kdCert_c16_8, p5kdCert_c16_9, p5kdCert_c16_10, p5kdCert_c16_11, p5kdCert_c16_12, p5kdCert_c16_13, p5kdCert_c16_14, p5kdCert_c16_15, p5kdCert_c16_16, p5kdCert_c16_17, p5kdCert_c16_18, p5kdCert_c16_19, p5kdCert_c16_20, p5kdCert_c16_21, p5kdCert_c16_22, p5kdCert_c16_23]

theorem p5kdCert_tet16 : p5kdCert.tetRow ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_0 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_1 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_2 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_3 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_4 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_5 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_6 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_7 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_8 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_9 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_10 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

end P5KDf

end GoldbergRevisited
