module

public import GoldbergRevisited.P5K25e

@[expose] public section

/-!
# Goldberg's 9-XXV (Koch 9/8-2), a Dirichlet region of the group Fm-3c, fills space (part 6)

Part 6 of the separation check of `p5k25Cert` (module `P5K25`): copies 19 to 23.
-/

namespace GoldbergRevisited

open Set

section P5K25f


theorem p5k25Cert_c19_17 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_18 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_19 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_20 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_21 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_22 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c19_23 : p5k25Cert.sepCell ⟨19, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row19 : p5k25Cert.sepRow ⟨19, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c19_0, p5k25Cert_c19_1, p5k25Cert_c19_2, p5k25Cert_c19_3, p5k25Cert_c19_4, p5k25Cert_c19_5, p5k25Cert_c19_6, p5k25Cert_c19_7, p5k25Cert_c19_8, p5k25Cert_c19_9, p5k25Cert_c19_10, p5k25Cert_c19_11, p5k25Cert_c19_12, p5k25Cert_c19_13, p5k25Cert_c19_14, p5k25Cert_c19_15, p5k25Cert_c19_16, p5k25Cert_c19_17, p5k25Cert_c19_18, p5k25Cert_c19_19, p5k25Cert_c19_20, p5k25Cert_c19_21, p5k25Cert_c19_22, p5k25Cert_c19_23]

theorem p5k25Cert_tet19 : p5k25Cert.tetRow ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_0 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_1 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_2 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_3 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_4 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_5 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_6 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_7 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_8 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_9 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_10 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_11 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_12 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_13 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_14 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_15 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_16 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_17 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_18 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_19 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_20 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_21 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_22 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c20_23 : p5k25Cert.sepCell ⟨20, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row20 : p5k25Cert.sepRow ⟨20, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c20_0, p5k25Cert_c20_1, p5k25Cert_c20_2, p5k25Cert_c20_3, p5k25Cert_c20_4, p5k25Cert_c20_5, p5k25Cert_c20_6, p5k25Cert_c20_7, p5k25Cert_c20_8, p5k25Cert_c20_9, p5k25Cert_c20_10, p5k25Cert_c20_11, p5k25Cert_c20_12, p5k25Cert_c20_13, p5k25Cert_c20_14, p5k25Cert_c20_15, p5k25Cert_c20_16, p5k25Cert_c20_17, p5k25Cert_c20_18, p5k25Cert_c20_19, p5k25Cert_c20_20, p5k25Cert_c20_21, p5k25Cert_c20_22, p5k25Cert_c20_23]

theorem p5k25Cert_tet20 : p5k25Cert.tetRow ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_0 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_1 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_2 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_3 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_4 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_5 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_6 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_7 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_8 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_9 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_10 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_11 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_12 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_13 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_14 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_15 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_16 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_17 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_18 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_19 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_20 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_21 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_22 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c21_23 : p5k25Cert.sepCell ⟨21, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row21 : p5k25Cert.sepRow ⟨21, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c21_0, p5k25Cert_c21_1, p5k25Cert_c21_2, p5k25Cert_c21_3, p5k25Cert_c21_4, p5k25Cert_c21_5, p5k25Cert_c21_6, p5k25Cert_c21_7, p5k25Cert_c21_8, p5k25Cert_c21_9, p5k25Cert_c21_10, p5k25Cert_c21_11, p5k25Cert_c21_12, p5k25Cert_c21_13, p5k25Cert_c21_14, p5k25Cert_c21_15, p5k25Cert_c21_16, p5k25Cert_c21_17, p5k25Cert_c21_18, p5k25Cert_c21_19, p5k25Cert_c21_20, p5k25Cert_c21_21, p5k25Cert_c21_22, p5k25Cert_c21_23]

theorem p5k25Cert_tet21 : p5k25Cert.tetRow ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_0 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_1 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_2 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_3 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_4 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_5 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_6 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_7 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_8 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_9 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_10 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_11 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_12 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_13 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_14 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_15 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_16 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_17 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_18 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_19 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_20 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_21 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_22 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c22_23 : p5k25Cert.sepCell ⟨22, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row22 : p5k25Cert.sepRow ⟨22, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c22_0, p5k25Cert_c22_1, p5k25Cert_c22_2, p5k25Cert_c22_3, p5k25Cert_c22_4, p5k25Cert_c22_5, p5k25Cert_c22_6, p5k25Cert_c22_7, p5k25Cert_c22_8, p5k25Cert_c22_9, p5k25Cert_c22_10, p5k25Cert_c22_11, p5k25Cert_c22_12, p5k25Cert_c22_13, p5k25Cert_c22_14, p5k25Cert_c22_15, p5k25Cert_c22_16, p5k25Cert_c22_17, p5k25Cert_c22_18, p5k25Cert_c22_19, p5k25Cert_c22_20, p5k25Cert_c22_21, p5k25Cert_c22_22, p5k25Cert_c22_23]

theorem p5k25Cert_tet22 : p5k25Cert.tetRow ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_0 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_1 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_2 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_3 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_4 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_5 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_6 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_7 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_8 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_9 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_10 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_11 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_12 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_13 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_14 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_15 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_16 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_17 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_18 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_19 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_20 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_21 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_22 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c23_23 : p5k25Cert.sepCell ⟨23, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row23 : p5k25Cert.sepRow ⟨23, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c23_0, p5k25Cert_c23_1, p5k25Cert_c23_2, p5k25Cert_c23_3, p5k25Cert_c23_4, p5k25Cert_c23_5, p5k25Cert_c23_6, p5k25Cert_c23_7, p5k25Cert_c23_8, p5k25Cert_c23_9, p5k25Cert_c23_10, p5k25Cert_c23_11, p5k25Cert_c23_12, p5k25Cert_c23_13, p5k25Cert_c23_14, p5k25Cert_c23_15, p5k25Cert_c23_16, p5k25Cert_c23_17, p5k25Cert_c23_18, p5k25Cert_c23_19, p5k25Cert_c23_20, p5k25Cert_c23_21, p5k25Cert_c23_22, p5k25Cert_c23_23]

end P5K25f

end GoldbergRevisited
