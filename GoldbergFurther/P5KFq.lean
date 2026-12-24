module

public import GoldbergFurther.P5KFp

@[expose] public section

/-!
# The further nine-faced space-filler 216-135, a Dirichlet region of the group I4_132, fills space (part 17)

Part 17 of the separation check of `p5kfCert` (module `P5KF`): copies 19 to 21.
-/

namespace GoldbergRevisited

open Set

section P5KFq


theorem p5kfCert_tet19 : p5kfCert.tetRow ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_0 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_1 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_2 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_3 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_4 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_5 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_6 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_7 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_8 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_9 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_10 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_11 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_12 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_13 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_14 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_15 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_16 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_17 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_18 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_19 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_20 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_21 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_22 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c20_23 : p5kfCert.sepCell ⟨20, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kfCert_row20 : p5kfCert.sepRow ⟨20, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kfCert_c20_0, p5kfCert_c20_1, p5kfCert_c20_2, p5kfCert_c20_3, p5kfCert_c20_4, p5kfCert_c20_5, p5kfCert_c20_6, p5kfCert_c20_7, p5kfCert_c20_8, p5kfCert_c20_9, p5kfCert_c20_10, p5kfCert_c20_11, p5kfCert_c20_12, p5kfCert_c20_13, p5kfCert_c20_14, p5kfCert_c20_15, p5kfCert_c20_16, p5kfCert_c20_17, p5kfCert_c20_18, p5kfCert_c20_19, p5kfCert_c20_20, p5kfCert_c20_21, p5kfCert_c20_22, p5kfCert_c20_23]

theorem p5kfCert_tet20 : p5kfCert.tetRow ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c21_0 : p5kfCert.sepCell ⟨21, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c21_1 : p5kfCert.sepCell ⟨21, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c21_2 : p5kfCert.sepCell ⟨21, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c21_3 : p5kfCert.sepCell ⟨21, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c21_4 : p5kfCert.sepCell ⟨21, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c21_5 : p5kfCert.sepCell ⟨21, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

end P5KFq

end GoldbergRevisited
