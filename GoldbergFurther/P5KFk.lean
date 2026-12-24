module

public import GoldbergFurther.P5KFj

@[expose] public section

/-!
# The further nine-faced space-filler 216-135, a Dirichlet region of the group I4_132, fills space (part 11)

Part 11 of the separation check of `p5kfCert` (module `P5KF`): copies 12 to 13.
-/

namespace GoldbergRevisited

open Set

section P5KFk


theorem p5kfCert_c12_7 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_8 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_9 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_10 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_11 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_12 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_13 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_14 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_15 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_16 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_17 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_18 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_19 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_20 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_21 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_22 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c12_23 : p5kfCert.sepCell ⟨12, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kfCert_row12 : p5kfCert.sepRow ⟨12, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kfCert_c12_0, p5kfCert_c12_1, p5kfCert_c12_2, p5kfCert_c12_3, p5kfCert_c12_4, p5kfCert_c12_5, p5kfCert_c12_6, p5kfCert_c12_7, p5kfCert_c12_8, p5kfCert_c12_9, p5kfCert_c12_10, p5kfCert_c12_11, p5kfCert_c12_12, p5kfCert_c12_13, p5kfCert_c12_14, p5kfCert_c12_15, p5kfCert_c12_16, p5kfCert_c12_17, p5kfCert_c12_18, p5kfCert_c12_19, p5kfCert_c12_20, p5kfCert_c12_21, p5kfCert_c12_22, p5kfCert_c12_23]

theorem p5kfCert_tet12 : p5kfCert.tetRow ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c13_0 : p5kfCert.sepCell ⟨13, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c13_1 : p5kfCert.sepCell ⟨13, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c13_2 : p5kfCert.sepCell ⟨13, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c13_3 : p5kfCert.sepCell ⟨13, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c13_4 : p5kfCert.sepCell ⟨13, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c13_5 : p5kfCert.sepCell ⟨13, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c13_6 : p5kfCert.sepCell ⟨13, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c13_7 : p5kfCert.sepCell ⟨13, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c13_8 : p5kfCert.sepCell ⟨13, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c13_9 : p5kfCert.sepCell ⟨13, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c13_10 : p5kfCert.sepCell ⟨13, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c13_11 : p5kfCert.sepCell ⟨13, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c13_12 : p5kfCert.sepCell ⟨13, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c13_13 : p5kfCert.sepCell ⟨13, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

end P5KFk

end GoldbergRevisited
