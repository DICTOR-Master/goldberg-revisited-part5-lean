module

public import GoldbergFurther.P5KDf

@[expose] public section

/-!
# The further nine-faced space-filler 36-143, a Dirichlet region of the group I-43d, fills space (part 7)

Part 7 of the separation check of `p5kdCert` (module `P5KD`): copies 17 to 20.
-/

namespace GoldbergRevisited

open Set

section P5KDg


theorem p5kdCert_c17_11 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_12 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_13 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_14 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_15 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_16 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_17 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_18 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_19 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_20 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_21 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_22 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c17_23 : p5kdCert.sepCell ⟨17, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row17 : p5kdCert.sepRow ⟨17, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c17_0, p5kdCert_c17_1, p5kdCert_c17_2, p5kdCert_c17_3, p5kdCert_c17_4, p5kdCert_c17_5, p5kdCert_c17_6, p5kdCert_c17_7, p5kdCert_c17_8, p5kdCert_c17_9, p5kdCert_c17_10, p5kdCert_c17_11, p5kdCert_c17_12, p5kdCert_c17_13, p5kdCert_c17_14, p5kdCert_c17_15, p5kdCert_c17_16, p5kdCert_c17_17, p5kdCert_c17_18, p5kdCert_c17_19, p5kdCert_c17_20, p5kdCert_c17_21, p5kdCert_c17_22, p5kdCert_c17_23]

theorem p5kdCert_tet17 : p5kdCert.tetRow ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_0 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_1 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_2 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_3 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_4 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_5 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_6 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_7 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_8 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_9 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_10 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_11 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_12 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_13 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_14 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_15 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_16 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_17 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_18 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_19 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_20 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_21 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_22 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c18_23 : p5kdCert.sepCell ⟨18, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row18 : p5kdCert.sepRow ⟨18, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c18_0, p5kdCert_c18_1, p5kdCert_c18_2, p5kdCert_c18_3, p5kdCert_c18_4, p5kdCert_c18_5, p5kdCert_c18_6, p5kdCert_c18_7, p5kdCert_c18_8, p5kdCert_c18_9, p5kdCert_c18_10, p5kdCert_c18_11, p5kdCert_c18_12, p5kdCert_c18_13, p5kdCert_c18_14, p5kdCert_c18_15, p5kdCert_c18_16, p5kdCert_c18_17, p5kdCert_c18_18, p5kdCert_c18_19, p5kdCert_c18_20, p5kdCert_c18_21, p5kdCert_c18_22, p5kdCert_c18_23]

theorem p5kdCert_tet18 : p5kdCert.tetRow ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_0 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_1 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_2 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_3 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_4 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_5 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_6 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_7 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_8 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_9 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_10 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_11 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_12 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_13 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_14 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_15 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_16 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_17 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_18 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_19 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_20 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_21 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_22 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c19_23 : p5kdCert.sepCell ⟨19, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row19 : p5kdCert.sepRow ⟨19, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c19_0, p5kdCert_c19_1, p5kdCert_c19_2, p5kdCert_c19_3, p5kdCert_c19_4, p5kdCert_c19_5, p5kdCert_c19_6, p5kdCert_c19_7, p5kdCert_c19_8, p5kdCert_c19_9, p5kdCert_c19_10, p5kdCert_c19_11, p5kdCert_c19_12, p5kdCert_c19_13, p5kdCert_c19_14, p5kdCert_c19_15, p5kdCert_c19_16, p5kdCert_c19_17, p5kdCert_c19_18, p5kdCert_c19_19, p5kdCert_c19_20, p5kdCert_c19_21, p5kdCert_c19_22, p5kdCert_c19_23]

theorem p5kdCert_tet19 : p5kdCert.tetRow ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_0 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_1 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_2 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_3 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_4 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_5 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_6 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_7 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_8 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_9 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_10 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_11 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_12 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c20_13 : p5kdCert.sepCell ⟨20, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

end P5KDg

end GoldbergRevisited
