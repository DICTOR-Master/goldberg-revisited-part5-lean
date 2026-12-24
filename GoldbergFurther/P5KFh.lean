module

public import GoldbergFurther.P5KFg

@[expose] public section

/-!
# The further nine-faced space-filler 216-135, a Dirichlet region of the group I4_132, fills space (part 8)

Part 8 of the separation check of `p5kfCert` (module `P5KF`): copies 8 to 9.
-/

namespace GoldbergRevisited

open Set

section P5KFh


theorem p5kfCert_c8_11 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_12 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_13 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_14 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_15 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_16 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_17 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_18 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_19 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_20 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_21 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_22 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c8_23 : p5kfCert.sepCell ⟨8, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kfCert_row8 : p5kfCert.sepRow ⟨8, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kfCert_c8_0, p5kfCert_c8_1, p5kfCert_c8_2, p5kfCert_c8_3, p5kfCert_c8_4, p5kfCert_c8_5, p5kfCert_c8_6, p5kfCert_c8_7, p5kfCert_c8_8, p5kfCert_c8_9, p5kfCert_c8_10, p5kfCert_c8_11, p5kfCert_c8_12, p5kfCert_c8_13, p5kfCert_c8_14, p5kfCert_c8_15, p5kfCert_c8_16, p5kfCert_c8_17, p5kfCert_c8_18, p5kfCert_c8_19, p5kfCert_c8_20, p5kfCert_c8_21, p5kfCert_c8_22, p5kfCert_c8_23]

theorem p5kfCert_tet8 : p5kfCert.tetRow ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_0 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_1 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_2 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_3 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_4 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_5 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_6 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_7 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_8 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_9 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_10 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_11 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_12 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_13 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_14 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_15 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_16 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c9_17 : p5kfCert.sepCell ⟨9, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

end P5KFh

end GoldbergRevisited
