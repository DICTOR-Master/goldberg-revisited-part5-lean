module

public import GoldbergFurther.P5KFc

@[expose] public section

/-!
# The further nine-faced space-filler 216-135, a Dirichlet region of the group I4_132, fills space (part 4)

Part 4 of the separation check of `p5kfCert` (module `P5KF`): copies 3 to 4.
-/

namespace GoldbergRevisited

open Set

section P5KFd


theorem p5kfCert_c3_8 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c3_9 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c3_10 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c3_11 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c3_12 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c3_13 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c3_14 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c3_15 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c3_16 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c3_17 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c3_18 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c3_19 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c3_20 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c3_21 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c3_22 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c3_23 : p5kfCert.sepCell ⟨3, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kfCert_row3 : p5kfCert.sepRow ⟨3, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kfCert_c3_0, p5kfCert_c3_1, p5kfCert_c3_2, p5kfCert_c3_3, p5kfCert_c3_4, p5kfCert_c3_5, p5kfCert_c3_6, p5kfCert_c3_7, p5kfCert_c3_8, p5kfCert_c3_9, p5kfCert_c3_10, p5kfCert_c3_11, p5kfCert_c3_12, p5kfCert_c3_13, p5kfCert_c3_14, p5kfCert_c3_15, p5kfCert_c3_16, p5kfCert_c3_17, p5kfCert_c3_18, p5kfCert_c3_19, p5kfCert_c3_20, p5kfCert_c3_21, p5kfCert_c3_22, p5kfCert_c3_23]

theorem p5kfCert_tet3 : p5kfCert.tetRow ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c4_0 : p5kfCert.sepCell ⟨4, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c4_1 : p5kfCert.sepCell ⟨4, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c4_2 : p5kfCert.sepCell ⟨4, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c4_3 : p5kfCert.sepCell ⟨4, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c4_4 : p5kfCert.sepCell ⟨4, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c4_5 : p5kfCert.sepCell ⟨4, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c4_6 : p5kfCert.sepCell ⟨4, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c4_7 : p5kfCert.sepCell ⟨4, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c4_8 : p5kfCert.sepCell ⟨4, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c4_9 : p5kfCert.sepCell ⟨4, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c4_10 : p5kfCert.sepCell ⟨4, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c4_11 : p5kfCert.sepCell ⟨4, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c4_12 : p5kfCert.sepCell ⟨4, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c4_13 : p5kfCert.sepCell ⟨4, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c4_14 : p5kfCert.sepCell ⟨4, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

end P5KFd

end GoldbergRevisited
