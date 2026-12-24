module

public import GoldbergFurther.P5KFm

@[expose] public section

/-!
# The further nine-faced space-filler 216-135, a Dirichlet region of the group I4_132, fills space (part 14)

Part 14 of the separation check of `p5kfCert` (module `P5KF`): copies 16 to 17.
-/

namespace GoldbergRevisited

open Set

section P5KFn


theorem p5kfCert_c16_3 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_4 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_5 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_6 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_7 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_8 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_9 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_10 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_11 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_12 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_13 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_14 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_15 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_16 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_17 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_18 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_19 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_20 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_21 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_22 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c16_23 : p5kfCert.sepCell ⟨16, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kfCert_row16 : p5kfCert.sepRow ⟨16, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kfCert_c16_0, p5kfCert_c16_1, p5kfCert_c16_2, p5kfCert_c16_3, p5kfCert_c16_4, p5kfCert_c16_5, p5kfCert_c16_6, p5kfCert_c16_7, p5kfCert_c16_8, p5kfCert_c16_9, p5kfCert_c16_10, p5kfCert_c16_11, p5kfCert_c16_12, p5kfCert_c16_13, p5kfCert_c16_14, p5kfCert_c16_15, p5kfCert_c16_16, p5kfCert_c16_17, p5kfCert_c16_18, p5kfCert_c16_19, p5kfCert_c16_20, p5kfCert_c16_21, p5kfCert_c16_22, p5kfCert_c16_23]

theorem p5kfCert_tet16 : p5kfCert.tetRow ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c17_0 : p5kfCert.sepCell ⟨17, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c17_1 : p5kfCert.sepCell ⟨17, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c17_2 : p5kfCert.sepCell ⟨17, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c17_3 : p5kfCert.sepCell ⟨17, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c17_4 : p5kfCert.sepCell ⟨17, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c17_5 : p5kfCert.sepCell ⟨17, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c17_6 : p5kfCert.sepCell ⟨17, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c17_7 : p5kfCert.sepCell ⟨17, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c17_8 : p5kfCert.sepCell ⟨17, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c17_9 : p5kfCert.sepCell ⟨17, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

end P5KFn

end GoldbergRevisited
