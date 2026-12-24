module

public import GoldbergRevisited.P5K25c

@[expose] public section

/-!
# Goldberg's 9-XXV (Koch 9/8-2), a Dirichlet region of the group Fm-3c, fills space (part 4)

Part 4 of the separation check of `p5k25Cert` (module `P5K25`): copies 11 to 15.
-/

namespace GoldbergRevisited

open Set

section P5K25d


theorem p5k25Cert_c11_3 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_4 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_5 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_6 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_7 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_8 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_9 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_10 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_11 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_12 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_13 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_14 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_15 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_16 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_17 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_18 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_19 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_20 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_21 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_22 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c11_23 : p5k25Cert.sepCell ⟨11, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row11 : p5k25Cert.sepRow ⟨11, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c11_0, p5k25Cert_c11_1, p5k25Cert_c11_2, p5k25Cert_c11_3, p5k25Cert_c11_4, p5k25Cert_c11_5, p5k25Cert_c11_6, p5k25Cert_c11_7, p5k25Cert_c11_8, p5k25Cert_c11_9, p5k25Cert_c11_10, p5k25Cert_c11_11, p5k25Cert_c11_12, p5k25Cert_c11_13, p5k25Cert_c11_14, p5k25Cert_c11_15, p5k25Cert_c11_16, p5k25Cert_c11_17, p5k25Cert_c11_18, p5k25Cert_c11_19, p5k25Cert_c11_20, p5k25Cert_c11_21, p5k25Cert_c11_22, p5k25Cert_c11_23]

theorem p5k25Cert_tet11 : p5k25Cert.tetRow ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_0 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_1 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_2 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_3 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_4 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_5 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_6 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_7 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_8 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_9 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_10 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_11 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_12 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_13 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_14 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_15 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_16 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_17 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_18 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_19 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_20 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_21 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_22 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c12_23 : p5k25Cert.sepCell ⟨12, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row12 : p5k25Cert.sepRow ⟨12, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c12_0, p5k25Cert_c12_1, p5k25Cert_c12_2, p5k25Cert_c12_3, p5k25Cert_c12_4, p5k25Cert_c12_5, p5k25Cert_c12_6, p5k25Cert_c12_7, p5k25Cert_c12_8, p5k25Cert_c12_9, p5k25Cert_c12_10, p5k25Cert_c12_11, p5k25Cert_c12_12, p5k25Cert_c12_13, p5k25Cert_c12_14, p5k25Cert_c12_15, p5k25Cert_c12_16, p5k25Cert_c12_17, p5k25Cert_c12_18, p5k25Cert_c12_19, p5k25Cert_c12_20, p5k25Cert_c12_21, p5k25Cert_c12_22, p5k25Cert_c12_23]

theorem p5k25Cert_tet12 : p5k25Cert.tetRow ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_0 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_1 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_2 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_3 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_4 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_5 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_6 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_7 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_8 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_9 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_10 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_11 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_12 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_13 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_14 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_15 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_16 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_17 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_18 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_19 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_20 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_21 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_22 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c13_23 : p5k25Cert.sepCell ⟨13, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row13 : p5k25Cert.sepRow ⟨13, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c13_0, p5k25Cert_c13_1, p5k25Cert_c13_2, p5k25Cert_c13_3, p5k25Cert_c13_4, p5k25Cert_c13_5, p5k25Cert_c13_6, p5k25Cert_c13_7, p5k25Cert_c13_8, p5k25Cert_c13_9, p5k25Cert_c13_10, p5k25Cert_c13_11, p5k25Cert_c13_12, p5k25Cert_c13_13, p5k25Cert_c13_14, p5k25Cert_c13_15, p5k25Cert_c13_16, p5k25Cert_c13_17, p5k25Cert_c13_18, p5k25Cert_c13_19, p5k25Cert_c13_20, p5k25Cert_c13_21, p5k25Cert_c13_22, p5k25Cert_c13_23]

theorem p5k25Cert_tet13 : p5k25Cert.tetRow ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_0 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_1 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_2 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_3 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_4 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_5 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_6 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_7 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_8 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_9 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_10 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_11 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_12 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_13 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_14 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_15 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_16 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_17 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_18 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_19 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_20 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_21 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_22 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c14_23 : p5k25Cert.sepCell ⟨14, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row14 : p5k25Cert.sepRow ⟨14, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c14_0, p5k25Cert_c14_1, p5k25Cert_c14_2, p5k25Cert_c14_3, p5k25Cert_c14_4, p5k25Cert_c14_5, p5k25Cert_c14_6, p5k25Cert_c14_7, p5k25Cert_c14_8, p5k25Cert_c14_9, p5k25Cert_c14_10, p5k25Cert_c14_11, p5k25Cert_c14_12, p5k25Cert_c14_13, p5k25Cert_c14_14, p5k25Cert_c14_15, p5k25Cert_c14_16, p5k25Cert_c14_17, p5k25Cert_c14_18, p5k25Cert_c14_19, p5k25Cert_c14_20, p5k25Cert_c14_21, p5k25Cert_c14_22, p5k25Cert_c14_23]

theorem p5k25Cert_tet14 : p5k25Cert.tetRow ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_0 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_1 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_2 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_3 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_4 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_5 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_6 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_7 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_8 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c15_9 : p5k25Cert.sepCell ⟨15, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

end P5K25d

end GoldbergRevisited
