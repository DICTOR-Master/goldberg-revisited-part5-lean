module

public import GoldbergRevisited.P5K25

@[expose] public section

/-!
# Goldberg's 9-XXV (Koch 9/8-2), a Dirichlet region of the group Fm-3c, fills space (part 2)

Part 2 of the separation check of `p5k25Cert` (module `P5K25`): copies 2 to 6.
-/

namespace GoldbergRevisited

open Set

section P5K25b


theorem p5k25Cert_c2_14 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_15 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_16 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_17 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_18 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_19 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_20 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_21 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_22 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_23 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row2 : p5k25Cert.sepRow ⟨2, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c2_0, p5k25Cert_c2_1, p5k25Cert_c2_2, p5k25Cert_c2_3, p5k25Cert_c2_4, p5k25Cert_c2_5, p5k25Cert_c2_6, p5k25Cert_c2_7, p5k25Cert_c2_8, p5k25Cert_c2_9, p5k25Cert_c2_10, p5k25Cert_c2_11, p5k25Cert_c2_12, p5k25Cert_c2_13, p5k25Cert_c2_14, p5k25Cert_c2_15, p5k25Cert_c2_16, p5k25Cert_c2_17, p5k25Cert_c2_18, p5k25Cert_c2_19, p5k25Cert_c2_20, p5k25Cert_c2_21, p5k25Cert_c2_22, p5k25Cert_c2_23]

theorem p5k25Cert_tet2 : p5k25Cert.tetRow ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_0 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_1 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_2 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_3 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_4 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_5 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_6 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_7 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_8 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_9 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_10 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_11 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_12 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_13 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_14 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_15 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_16 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_17 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_18 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_19 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_20 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_21 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_22 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c3_23 : p5k25Cert.sepCell ⟨3, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row3 : p5k25Cert.sepRow ⟨3, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c3_0, p5k25Cert_c3_1, p5k25Cert_c3_2, p5k25Cert_c3_3, p5k25Cert_c3_4, p5k25Cert_c3_5, p5k25Cert_c3_6, p5k25Cert_c3_7, p5k25Cert_c3_8, p5k25Cert_c3_9, p5k25Cert_c3_10, p5k25Cert_c3_11, p5k25Cert_c3_12, p5k25Cert_c3_13, p5k25Cert_c3_14, p5k25Cert_c3_15, p5k25Cert_c3_16, p5k25Cert_c3_17, p5k25Cert_c3_18, p5k25Cert_c3_19, p5k25Cert_c3_20, p5k25Cert_c3_21, p5k25Cert_c3_22, p5k25Cert_c3_23]

theorem p5k25Cert_tet3 : p5k25Cert.tetRow ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_0 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_1 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_2 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_3 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_4 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_5 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_6 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_7 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_8 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_9 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_10 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_11 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_12 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_13 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_14 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_15 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_16 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_17 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_18 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_19 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_20 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_21 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_22 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c4_23 : p5k25Cert.sepCell ⟨4, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row4 : p5k25Cert.sepRow ⟨4, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c4_0, p5k25Cert_c4_1, p5k25Cert_c4_2, p5k25Cert_c4_3, p5k25Cert_c4_4, p5k25Cert_c4_5, p5k25Cert_c4_6, p5k25Cert_c4_7, p5k25Cert_c4_8, p5k25Cert_c4_9, p5k25Cert_c4_10, p5k25Cert_c4_11, p5k25Cert_c4_12, p5k25Cert_c4_13, p5k25Cert_c4_14, p5k25Cert_c4_15, p5k25Cert_c4_16, p5k25Cert_c4_17, p5k25Cert_c4_18, p5k25Cert_c4_19, p5k25Cert_c4_20, p5k25Cert_c4_21, p5k25Cert_c4_22, p5k25Cert_c4_23]

theorem p5k25Cert_tet4 : p5k25Cert.tetRow ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_0 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_1 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_2 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_3 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_4 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_5 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_6 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_7 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_8 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_9 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_10 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_11 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_12 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_13 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_14 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_15 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_16 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_17 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_18 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_19 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_20 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_21 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_22 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c5_23 : p5k25Cert.sepCell ⟨5, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row5 : p5k25Cert.sepRow ⟨5, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c5_0, p5k25Cert_c5_1, p5k25Cert_c5_2, p5k25Cert_c5_3, p5k25Cert_c5_4, p5k25Cert_c5_5, p5k25Cert_c5_6, p5k25Cert_c5_7, p5k25Cert_c5_8, p5k25Cert_c5_9, p5k25Cert_c5_10, p5k25Cert_c5_11, p5k25Cert_c5_12, p5k25Cert_c5_13, p5k25Cert_c5_14, p5k25Cert_c5_15, p5k25Cert_c5_16, p5k25Cert_c5_17, p5k25Cert_c5_18, p5k25Cert_c5_19, p5k25Cert_c5_20, p5k25Cert_c5_21, p5k25Cert_c5_22, p5k25Cert_c5_23]

theorem p5k25Cert_tet5 : p5k25Cert.tetRow ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_0 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_1 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_2 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_3 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_4 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_5 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_6 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_7 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_8 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_9 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_10 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_11 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_12 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_13 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_14 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_15 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_16 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_17 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_18 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_19 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_20 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

end P5K25b

end GoldbergRevisited
