module

public import GoldbergFurther.P5KDd

@[expose] public section

/-!
# The further nine-faced space-filler 36-143, a Dirichlet region of the group I-43d, fills space (part 5)

Part 5 of the separation check of `p5kdCert` (module `P5KD`): copies 11 to 14.
-/

namespace GoldbergRevisited

open Set

section P5KDe


theorem p5kdCert_c11_5 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_6 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_7 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_8 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_9 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_10 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_11 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_12 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_13 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_14 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_15 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_16 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_17 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_18 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_19 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_20 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_21 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_22 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c11_23 : p5kdCert.sepCell ⟨11, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row11 : p5kdCert.sepRow ⟨11, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c11_0, p5kdCert_c11_1, p5kdCert_c11_2, p5kdCert_c11_3, p5kdCert_c11_4, p5kdCert_c11_5, p5kdCert_c11_6, p5kdCert_c11_7, p5kdCert_c11_8, p5kdCert_c11_9, p5kdCert_c11_10, p5kdCert_c11_11, p5kdCert_c11_12, p5kdCert_c11_13, p5kdCert_c11_14, p5kdCert_c11_15, p5kdCert_c11_16, p5kdCert_c11_17, p5kdCert_c11_18, p5kdCert_c11_19, p5kdCert_c11_20, p5kdCert_c11_21, p5kdCert_c11_22, p5kdCert_c11_23]

theorem p5kdCert_tet11 : p5kdCert.tetRow ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_0 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_1 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_2 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_3 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_4 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_5 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_6 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_7 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_8 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_9 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_10 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_11 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_12 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_13 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_14 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_15 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_16 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_17 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_18 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_19 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_20 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_21 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_22 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c12_23 : p5kdCert.sepCell ⟨12, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row12 : p5kdCert.sepRow ⟨12, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c12_0, p5kdCert_c12_1, p5kdCert_c12_2, p5kdCert_c12_3, p5kdCert_c12_4, p5kdCert_c12_5, p5kdCert_c12_6, p5kdCert_c12_7, p5kdCert_c12_8, p5kdCert_c12_9, p5kdCert_c12_10, p5kdCert_c12_11, p5kdCert_c12_12, p5kdCert_c12_13, p5kdCert_c12_14, p5kdCert_c12_15, p5kdCert_c12_16, p5kdCert_c12_17, p5kdCert_c12_18, p5kdCert_c12_19, p5kdCert_c12_20, p5kdCert_c12_21, p5kdCert_c12_22, p5kdCert_c12_23]

theorem p5kdCert_tet12 : p5kdCert.tetRow ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_0 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_1 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_2 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_3 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_4 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_5 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_6 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_7 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_8 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_9 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_10 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_11 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_12 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_13 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_14 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_15 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_16 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_17 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_18 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_19 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_20 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_21 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_22 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c13_23 : p5kdCert.sepCell ⟨13, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row13 : p5kdCert.sepRow ⟨13, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c13_0, p5kdCert_c13_1, p5kdCert_c13_2, p5kdCert_c13_3, p5kdCert_c13_4, p5kdCert_c13_5, p5kdCert_c13_6, p5kdCert_c13_7, p5kdCert_c13_8, p5kdCert_c13_9, p5kdCert_c13_10, p5kdCert_c13_11, p5kdCert_c13_12, p5kdCert_c13_13, p5kdCert_c13_14, p5kdCert_c13_15, p5kdCert_c13_16, p5kdCert_c13_17, p5kdCert_c13_18, p5kdCert_c13_19, p5kdCert_c13_20, p5kdCert_c13_21, p5kdCert_c13_22, p5kdCert_c13_23]

theorem p5kdCert_tet13 : p5kdCert.tetRow ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_0 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_1 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_2 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_3 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_4 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_5 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_6 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c14_7 : p5kdCert.sepCell ⟨14, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

end P5KDe

end GoldbergRevisited
