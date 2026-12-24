module

public import GoldbergFurther.P5KD

@[expose] public section

/-!
# The further nine-faced space-filler 36-143, a Dirichlet region of the group I-43d, fills space (part 2)

Part 2 of the separation check of `p5kdCert` (module `P5KD`): copies 1 to 4.
-/

namespace GoldbergRevisited

open Set

section P5KDb


theorem p5kdCert_c1_21 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_22 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_23 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row1 : p5kdCert.sepRow ⟨1, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c1_0, p5kdCert_c1_1, p5kdCert_c1_2, p5kdCert_c1_3, p5kdCert_c1_4, p5kdCert_c1_5, p5kdCert_c1_6, p5kdCert_c1_7, p5kdCert_c1_8, p5kdCert_c1_9, p5kdCert_c1_10, p5kdCert_c1_11, p5kdCert_c1_12, p5kdCert_c1_13, p5kdCert_c1_14, p5kdCert_c1_15, p5kdCert_c1_16, p5kdCert_c1_17, p5kdCert_c1_18, p5kdCert_c1_19, p5kdCert_c1_20, p5kdCert_c1_21, p5kdCert_c1_22, p5kdCert_c1_23]

theorem p5kdCert_tet1 : p5kdCert.tetRow ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_0 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_1 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_2 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_3 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_4 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_5 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_6 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_7 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_8 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_9 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_10 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_11 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_12 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_13 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_14 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_15 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_16 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_17 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_18 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_19 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_20 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_21 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_22 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c2_23 : p5kdCert.sepCell ⟨2, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row2 : p5kdCert.sepRow ⟨2, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c2_0, p5kdCert_c2_1, p5kdCert_c2_2, p5kdCert_c2_3, p5kdCert_c2_4, p5kdCert_c2_5, p5kdCert_c2_6, p5kdCert_c2_7, p5kdCert_c2_8, p5kdCert_c2_9, p5kdCert_c2_10, p5kdCert_c2_11, p5kdCert_c2_12, p5kdCert_c2_13, p5kdCert_c2_14, p5kdCert_c2_15, p5kdCert_c2_16, p5kdCert_c2_17, p5kdCert_c2_18, p5kdCert_c2_19, p5kdCert_c2_20, p5kdCert_c2_21, p5kdCert_c2_22, p5kdCert_c2_23]

theorem p5kdCert_tet2 : p5kdCert.tetRow ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_0 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_1 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_2 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_3 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_4 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_5 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_6 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_7 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_8 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_9 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_10 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_11 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_12 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_13 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_14 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_15 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_16 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_17 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_18 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_19 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_20 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_21 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_22 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c3_23 : p5kdCert.sepCell ⟨3, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row3 : p5kdCert.sepRow ⟨3, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c3_0, p5kdCert_c3_1, p5kdCert_c3_2, p5kdCert_c3_3, p5kdCert_c3_4, p5kdCert_c3_5, p5kdCert_c3_6, p5kdCert_c3_7, p5kdCert_c3_8, p5kdCert_c3_9, p5kdCert_c3_10, p5kdCert_c3_11, p5kdCert_c3_12, p5kdCert_c3_13, p5kdCert_c3_14, p5kdCert_c3_15, p5kdCert_c3_16, p5kdCert_c3_17, p5kdCert_c3_18, p5kdCert_c3_19, p5kdCert_c3_20, p5kdCert_c3_21, p5kdCert_c3_22, p5kdCert_c3_23]

theorem p5kdCert_tet3 : p5kdCert.tetRow ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_0 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_1 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_2 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_3 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_4 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_5 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_6 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_7 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_8 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_9 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_10 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_11 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_12 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_13 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_14 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_15 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_16 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_17 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_18 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_19 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_20 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_21 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_22 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c4_23 : p5kdCert.sepCell ⟨4, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row4 : p5kdCert.sepRow ⟨4, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c4_0, p5kdCert_c4_1, p5kdCert_c4_2, p5kdCert_c4_3, p5kdCert_c4_4, p5kdCert_c4_5, p5kdCert_c4_6, p5kdCert_c4_7, p5kdCert_c4_8, p5kdCert_c4_9, p5kdCert_c4_10, p5kdCert_c4_11, p5kdCert_c4_12, p5kdCert_c4_13, p5kdCert_c4_14, p5kdCert_c4_15, p5kdCert_c4_16, p5kdCert_c4_17, p5kdCert_c4_18, p5kdCert_c4_19, p5kdCert_c4_20, p5kdCert_c4_21, p5kdCert_c4_22, p5kdCert_c4_23]

end P5KDb

end GoldbergRevisited
