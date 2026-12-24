module

public import GoldbergFurther.P5KFi

@[expose] public section

/-!
# The further nine-faced space-filler 216-135, a Dirichlet region of the group I4_132, fills space (part 10)

Part 10 of the separation check of `p5kfCert` (module `P5KF`): copies 11 to 12.
-/

namespace GoldbergRevisited

open Set

section P5KFj


theorem p5kfCert_c11_0 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_1 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_2 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_3 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_4 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_5 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_6 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_7 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_8 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_9 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_10 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_11 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_12 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_13 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_14 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_15 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_16 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_17 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_18 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_19 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_20 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_21 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_22 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c11_23 : p5kfCert.sepCell ⟨11, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kfCert_row11 : p5kfCert.sepRow ⟨11, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kfCert_c11_0, p5kfCert_c11_1, p5kfCert_c11_2, p5kfCert_c11_3, p5kfCert_c11_4, p5kfCert_c11_5, p5kfCert_c11_6, p5kfCert_c11_7, p5kfCert_c11_8, p5kfCert_c11_9, p5kfCert_c11_10, p5kfCert_c11_11, p5kfCert_c11_12, p5kfCert_c11_13, p5kfCert_c11_14, p5kfCert_c11_15, p5kfCert_c11_16, p5kfCert_c11_17, p5kfCert_c11_18, p5kfCert_c11_19, p5kfCert_c11_20, p5kfCert_c11_21, p5kfCert_c11_22, p5kfCert_c11_23]

theorem p5kfCert_tet11 : p5kfCert.tetRow ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_0 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_1 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_2 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_3 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_4 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_5 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_6 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

end P5KFj

end GoldbergRevisited
