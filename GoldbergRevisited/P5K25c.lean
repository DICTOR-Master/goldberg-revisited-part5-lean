module

public import GoldbergRevisited.P5K25b

@[expose] public section

/-!
# Goldberg's 9-XXV (Koch 9/8-2), a Dirichlet region of the group Fm-3c, fills space (part 3)

Part 3 of the separation check of `p5k25Cert` (module `P5K25`): copies 6 to 11.
-/

namespace GoldbergRevisited

open Set

section P5K25c


theorem p5k25Cert_c6_21 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_22 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c6_23 : p5k25Cert.sepCell ⟨6, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row6 : p5k25Cert.sepRow ⟨6, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c6_0, p5k25Cert_c6_1, p5k25Cert_c6_2, p5k25Cert_c6_3, p5k25Cert_c6_4, p5k25Cert_c6_5, p5k25Cert_c6_6, p5k25Cert_c6_7, p5k25Cert_c6_8, p5k25Cert_c6_9, p5k25Cert_c6_10, p5k25Cert_c6_11, p5k25Cert_c6_12, p5k25Cert_c6_13, p5k25Cert_c6_14, p5k25Cert_c6_15, p5k25Cert_c6_16, p5k25Cert_c6_17, p5k25Cert_c6_18, p5k25Cert_c6_19, p5k25Cert_c6_20, p5k25Cert_c6_21, p5k25Cert_c6_22, p5k25Cert_c6_23]

theorem p5k25Cert_tet6 : p5k25Cert.tetRow ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_0 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_1 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_2 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_3 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_4 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_5 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_6 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_7 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_8 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_9 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_10 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_11 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_12 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_13 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_14 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_15 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_16 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_17 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_18 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_19 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_20 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_21 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_22 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c7_23 : p5k25Cert.sepCell ⟨7, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row7 : p5k25Cert.sepRow ⟨7, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c7_0, p5k25Cert_c7_1, p5k25Cert_c7_2, p5k25Cert_c7_3, p5k25Cert_c7_4, p5k25Cert_c7_5, p5k25Cert_c7_6, p5k25Cert_c7_7, p5k25Cert_c7_8, p5k25Cert_c7_9, p5k25Cert_c7_10, p5k25Cert_c7_11, p5k25Cert_c7_12, p5k25Cert_c7_13, p5k25Cert_c7_14, p5k25Cert_c7_15, p5k25Cert_c7_16, p5k25Cert_c7_17, p5k25Cert_c7_18, p5k25Cert_c7_19, p5k25Cert_c7_20, p5k25Cert_c7_21, p5k25Cert_c7_22, p5k25Cert_c7_23]

theorem p5k25Cert_tet7 : p5k25Cert.tetRow ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_0 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_1 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_2 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_3 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_4 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_5 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_6 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_7 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_8 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_9 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_10 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_11 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_12 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_13 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_14 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_15 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_16 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_17 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_18 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_19 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_20 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_21 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_22 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c8_23 : p5k25Cert.sepCell ⟨8, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row8 : p5k25Cert.sepRow ⟨8, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c8_0, p5k25Cert_c8_1, p5k25Cert_c8_2, p5k25Cert_c8_3, p5k25Cert_c8_4, p5k25Cert_c8_5, p5k25Cert_c8_6, p5k25Cert_c8_7, p5k25Cert_c8_8, p5k25Cert_c8_9, p5k25Cert_c8_10, p5k25Cert_c8_11, p5k25Cert_c8_12, p5k25Cert_c8_13, p5k25Cert_c8_14, p5k25Cert_c8_15, p5k25Cert_c8_16, p5k25Cert_c8_17, p5k25Cert_c8_18, p5k25Cert_c8_19, p5k25Cert_c8_20, p5k25Cert_c8_21, p5k25Cert_c8_22, p5k25Cert_c8_23]

theorem p5k25Cert_tet8 : p5k25Cert.tetRow ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_0 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_1 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_2 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_3 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_4 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_5 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_6 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_7 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_8 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_9 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_10 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_11 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_12 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_13 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_14 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_15 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_16 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_17 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_18 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_19 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_20 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_21 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_22 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c9_23 : p5k25Cert.sepCell ⟨9, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row9 : p5k25Cert.sepRow ⟨9, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c9_0, p5k25Cert_c9_1, p5k25Cert_c9_2, p5k25Cert_c9_3, p5k25Cert_c9_4, p5k25Cert_c9_5, p5k25Cert_c9_6, p5k25Cert_c9_7, p5k25Cert_c9_8, p5k25Cert_c9_9, p5k25Cert_c9_10, p5k25Cert_c9_11, p5k25Cert_c9_12, p5k25Cert_c9_13, p5k25Cert_c9_14, p5k25Cert_c9_15, p5k25Cert_c9_16, p5k25Cert_c9_17, p5k25Cert_c9_18, p5k25Cert_c9_19, p5k25Cert_c9_20, p5k25Cert_c9_21, p5k25Cert_c9_22, p5k25Cert_c9_23]

theorem p5k25Cert_tet9 : p5k25Cert.tetRow ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_0 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_1 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_2 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_3 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_4 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_5 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_6 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_7 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_8 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_9 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_10 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_11 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_12 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_13 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_14 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_15 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_16 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_17 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_18 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_19 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_20 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_21 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_22 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c10_23 : p5k25Cert.sepCell ⟨10, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row10 : p5k25Cert.sepRow ⟨10, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c10_0, p5k25Cert_c10_1, p5k25Cert_c10_2, p5k25Cert_c10_3, p5k25Cert_c10_4, p5k25Cert_c10_5, p5k25Cert_c10_6, p5k25Cert_c10_7, p5k25Cert_c10_8, p5k25Cert_c10_9, p5k25Cert_c10_10, p5k25Cert_c10_11, p5k25Cert_c10_12, p5k25Cert_c10_13, p5k25Cert_c10_14, p5k25Cert_c10_15, p5k25Cert_c10_16, p5k25Cert_c10_17, p5k25Cert_c10_18, p5k25Cert_c10_19, p5k25Cert_c10_20, p5k25Cert_c10_21, p5k25Cert_c10_22, p5k25Cert_c10_23]

theorem p5k25Cert_tet10 : p5k25Cert.tetRow ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_0 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_1 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_2 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

end P5K25c

end GoldbergRevisited
