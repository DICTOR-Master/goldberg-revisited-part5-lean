module

public import GoldbergRevisited.P5K25d

@[expose] public section

/-!
# Goldberg's 9-XXV (Koch 9/8-2), a Dirichlet region of the group Fm-3c, fills space (part 5)

Part 5 of the separation check of `p5k25Cert` (module `P5K25`): copies 15 to 19.
-/

namespace GoldbergRevisited

open Set

section P5K25e


theorem p5k25Cert_c15_10 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_11 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_12 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_13 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_14 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_15 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_16 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_17 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_18 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_19 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_20 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_21 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_22 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_23 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row15 : p5k25Cert.sepRow ⟨15, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c15_0, p5k25Cert_c15_1, p5k25Cert_c15_2, p5k25Cert_c15_3, p5k25Cert_c15_4, p5k25Cert_c15_5, p5k25Cert_c15_6, p5k25Cert_c15_7, p5k25Cert_c15_8, p5k25Cert_c15_9, p5k25Cert_c15_10, p5k25Cert_c15_11, p5k25Cert_c15_12, p5k25Cert_c15_13, p5k25Cert_c15_14, p5k25Cert_c15_15, p5k25Cert_c15_16, p5k25Cert_c15_17, p5k25Cert_c15_18, p5k25Cert_c15_19, p5k25Cert_c15_20, p5k25Cert_c15_21, p5k25Cert_c15_22, p5k25Cert_c15_23]

theorem p5k25Cert_tet15 : p5k25Cert.tetRow ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_0 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_1 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_2 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_3 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_4 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_5 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_6 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_7 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_8 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_9 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_10 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_11 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_12 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_13 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_14 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_15 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_16 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_17 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_18 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_19 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_20 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_21 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_22 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c16_23 : p5k25Cert.sepCell ⟨16, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row16 : p5k25Cert.sepRow ⟨16, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c16_0, p5k25Cert_c16_1, p5k25Cert_c16_2, p5k25Cert_c16_3, p5k25Cert_c16_4, p5k25Cert_c16_5, p5k25Cert_c16_6, p5k25Cert_c16_7, p5k25Cert_c16_8, p5k25Cert_c16_9, p5k25Cert_c16_10, p5k25Cert_c16_11, p5k25Cert_c16_12, p5k25Cert_c16_13, p5k25Cert_c16_14, p5k25Cert_c16_15, p5k25Cert_c16_16, p5k25Cert_c16_17, p5k25Cert_c16_18, p5k25Cert_c16_19, p5k25Cert_c16_20, p5k25Cert_c16_21, p5k25Cert_c16_22, p5k25Cert_c16_23]

theorem p5k25Cert_tet16 : p5k25Cert.tetRow ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_0 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_1 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_2 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_3 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_4 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_5 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_6 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_7 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_8 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_9 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_10 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_11 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_12 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_13 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_14 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_15 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_16 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_17 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_18 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_19 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_20 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_21 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_22 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c17_23 : p5k25Cert.sepCell ⟨17, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row17 : p5k25Cert.sepRow ⟨17, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c17_0, p5k25Cert_c17_1, p5k25Cert_c17_2, p5k25Cert_c17_3, p5k25Cert_c17_4, p5k25Cert_c17_5, p5k25Cert_c17_6, p5k25Cert_c17_7, p5k25Cert_c17_8, p5k25Cert_c17_9, p5k25Cert_c17_10, p5k25Cert_c17_11, p5k25Cert_c17_12, p5k25Cert_c17_13, p5k25Cert_c17_14, p5k25Cert_c17_15, p5k25Cert_c17_16, p5k25Cert_c17_17, p5k25Cert_c17_18, p5k25Cert_c17_19, p5k25Cert_c17_20, p5k25Cert_c17_21, p5k25Cert_c17_22, p5k25Cert_c17_23]

theorem p5k25Cert_tet17 : p5k25Cert.tetRow ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_0 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_1 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_2 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_3 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_4 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_5 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_6 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_7 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_8 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_9 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_10 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_11 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_12 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_13 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_14 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_15 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_16 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_17 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_18 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_19 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_20 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_21 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_22 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c18_23 : p5k25Cert.sepCell ⟨18, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row18 : p5k25Cert.sepRow ⟨18, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c18_0, p5k25Cert_c18_1, p5k25Cert_c18_2, p5k25Cert_c18_3, p5k25Cert_c18_4, p5k25Cert_c18_5, p5k25Cert_c18_6, p5k25Cert_c18_7, p5k25Cert_c18_8, p5k25Cert_c18_9, p5k25Cert_c18_10, p5k25Cert_c18_11, p5k25Cert_c18_12, p5k25Cert_c18_13, p5k25Cert_c18_14, p5k25Cert_c18_15, p5k25Cert_c18_16, p5k25Cert_c18_17, p5k25Cert_c18_18, p5k25Cert_c18_19, p5k25Cert_c18_20, p5k25Cert_c18_21, p5k25Cert_c18_22, p5k25Cert_c18_23]

theorem p5k25Cert_tet18 : p5k25Cert.tetRow ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_0 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_1 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_2 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_3 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_4 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_5 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_6 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_7 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_8 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_9 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_10 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_11 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_12 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_13 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_14 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_15 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_16 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

end P5K25e

end GoldbergRevisited
