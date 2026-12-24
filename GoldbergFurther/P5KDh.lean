module

public import GoldbergFurther.P5KDg

@[expose] public section

/-!
# The further nine-faced space-filler 36-143, a Dirichlet region of the group I-43d, fills space (part 8)

Part 8 of the separation check of `p5kdCert` (module `P5KD`): copies 20 to 23.
-/

namespace GoldbergRevisited

open Set

section P5KDh


theorem p5kdCert_c20_14 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_15 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_16 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_17 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_18 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_19 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_20 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_21 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_22 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_23 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row20 : p5kdCert.sepRow ⟨20, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c20_0, p5kdCert_c20_1, p5kdCert_c20_2, p5kdCert_c20_3, p5kdCert_c20_4, p5kdCert_c20_5, p5kdCert_c20_6, p5kdCert_c20_7, p5kdCert_c20_8, p5kdCert_c20_9, p5kdCert_c20_10, p5kdCert_c20_11, p5kdCert_c20_12, p5kdCert_c20_13, p5kdCert_c20_14, p5kdCert_c20_15, p5kdCert_c20_16, p5kdCert_c20_17, p5kdCert_c20_18, p5kdCert_c20_19, p5kdCert_c20_20, p5kdCert_c20_21, p5kdCert_c20_22, p5kdCert_c20_23]

theorem p5kdCert_tet20 : p5kdCert.tetRow ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_0 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_1 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_2 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_3 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_4 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_5 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_6 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_7 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_8 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_9 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_10 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_11 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_12 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_13 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_14 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_15 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_16 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_17 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_18 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_19 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_20 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_21 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_22 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c21_23 : p5kdCert.sepCell ⟨21, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row21 : p5kdCert.sepRow ⟨21, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c21_0, p5kdCert_c21_1, p5kdCert_c21_2, p5kdCert_c21_3, p5kdCert_c21_4, p5kdCert_c21_5, p5kdCert_c21_6, p5kdCert_c21_7, p5kdCert_c21_8, p5kdCert_c21_9, p5kdCert_c21_10, p5kdCert_c21_11, p5kdCert_c21_12, p5kdCert_c21_13, p5kdCert_c21_14, p5kdCert_c21_15, p5kdCert_c21_16, p5kdCert_c21_17, p5kdCert_c21_18, p5kdCert_c21_19, p5kdCert_c21_20, p5kdCert_c21_21, p5kdCert_c21_22, p5kdCert_c21_23]

theorem p5kdCert_tet21 : p5kdCert.tetRow ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_0 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_1 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_2 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_3 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_4 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_5 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_6 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_7 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_8 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_9 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_10 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_11 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_12 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_13 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_14 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_15 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_16 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_17 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_18 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_19 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_20 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_21 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_22 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c22_23 : p5kdCert.sepCell ⟨22, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row22 : p5kdCert.sepRow ⟨22, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c22_0, p5kdCert_c22_1, p5kdCert_c22_2, p5kdCert_c22_3, p5kdCert_c22_4, p5kdCert_c22_5, p5kdCert_c22_6, p5kdCert_c22_7, p5kdCert_c22_8, p5kdCert_c22_9, p5kdCert_c22_10, p5kdCert_c22_11, p5kdCert_c22_12, p5kdCert_c22_13, p5kdCert_c22_14, p5kdCert_c22_15, p5kdCert_c22_16, p5kdCert_c22_17, p5kdCert_c22_18, p5kdCert_c22_19, p5kdCert_c22_20, p5kdCert_c22_21, p5kdCert_c22_22, p5kdCert_c22_23]

theorem p5kdCert_tet22 : p5kdCert.tetRow ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_0 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_1 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_2 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_3 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_4 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_5 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_6 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_7 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_8 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_9 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_10 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_11 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_12 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_13 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_14 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_15 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_16 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

end P5KDh

end GoldbergRevisited
