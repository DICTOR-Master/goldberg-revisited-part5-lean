module

public import GoldbergFurther.P5KF

@[expose] public section

/-!
# The further nine-faced space-filler 216-135, a Dirichlet region of the group I4_132, fills space (part 2)

Part 2 of the separation check of `p5kfCert` (module `P5KF`): copies 0 to 2.
-/

namespace GoldbergRevisited

open Set

section P5KFb


theorem p5kfCert_c0_19 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_20 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_21 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_22 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_23 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kfCert_row0 : p5kfCert.sepRow ⟨0, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kfCert_c0_0, p5kfCert_c0_1, p5kfCert_c0_2, p5kfCert_c0_3, p5kfCert_c0_4, p5kfCert_c0_5, p5kfCert_c0_6, p5kfCert_c0_7, p5kfCert_c0_8, p5kfCert_c0_9, p5kfCert_c0_10, p5kfCert_c0_11, p5kfCert_c0_12, p5kfCert_c0_13, p5kfCert_c0_14, p5kfCert_c0_15, p5kfCert_c0_16, p5kfCert_c0_17, p5kfCert_c0_18, p5kfCert_c0_19, p5kfCert_c0_20, p5kfCert_c0_21, p5kfCert_c0_22, p5kfCert_c0_23]

theorem p5kfCert_tet0 : p5kfCert.tetRow ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_0 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_1 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_2 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_3 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_4 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_5 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_6 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_7 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_8 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_9 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_10 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_11 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_12 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_13 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_14 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_15 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_16 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_17 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_18 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_19 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_20 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_21 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_22 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c1_23 : p5kfCert.sepCell ⟨1, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kfCert_row1 : p5kfCert.sepRow ⟨1, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kfCert_c1_0, p5kfCert_c1_1, p5kfCert_c1_2, p5kfCert_c1_3, p5kfCert_c1_4, p5kfCert_c1_5, p5kfCert_c1_6, p5kfCert_c1_7, p5kfCert_c1_8, p5kfCert_c1_9, p5kfCert_c1_10, p5kfCert_c1_11, p5kfCert_c1_12, p5kfCert_c1_13, p5kfCert_c1_14, p5kfCert_c1_15, p5kfCert_c1_16, p5kfCert_c1_17, p5kfCert_c1_18, p5kfCert_c1_19, p5kfCert_c1_20, p5kfCert_c1_21, p5kfCert_c1_22, p5kfCert_c1_23]

theorem p5kfCert_tet1 : p5kfCert.tetRow ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c2_0 : p5kfCert.sepCell ⟨2, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

end P5KFb

end GoldbergRevisited
