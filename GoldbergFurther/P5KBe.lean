module

public import GoldbergFurther.P5KBd

@[expose] public section

/-!
# The further nine-faced space-filler 252-38, a Dirichlet region of the group Pn-3m, fills space (part 5)

Part 5 of the separation check of `p5kbCert` (module `P5KB`): copies 3 to 4.
-/

namespace GoldbergRevisited

open Set

section P5KBe


theorem p5kbCert_c3_22 : p5kbCert.sepCell ⟨3, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c3_23 : p5kbCert.sepCell ⟨3, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kbCert_row3 : p5kbCert.sepRow ⟨3, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kbCert_c3_0, p5kbCert_c3_1, p5kbCert_c3_2, p5kbCert_c3_3, p5kbCert_c3_4, p5kbCert_c3_5, p5kbCert_c3_6, p5kbCert_c3_7, p5kbCert_c3_8, p5kbCert_c3_9, p5kbCert_c3_10, p5kbCert_c3_11, p5kbCert_c3_12, p5kbCert_c3_13, p5kbCert_c3_14, p5kbCert_c3_15, p5kbCert_c3_16, p5kbCert_c3_17, p5kbCert_c3_18, p5kbCert_c3_19, p5kbCert_c3_20, p5kbCert_c3_21, p5kbCert_c3_22, p5kbCert_c3_23]

theorem p5kbCert_tet3 : p5kbCert.tetRow ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_0 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_1 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_2 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_3 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_4 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_5 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_6 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_7 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_8 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_9 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_10 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_11 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_12 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_13 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_14 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_15 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_16 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_17 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_18 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_19 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_20 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_21 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_22 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c4_23 : p5kbCert.sepCell ⟨4, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kbCert_row4 : p5kbCert.sepRow ⟨4, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kbCert_c4_0, p5kbCert_c4_1, p5kbCert_c4_2, p5kbCert_c4_3, p5kbCert_c4_4, p5kbCert_c4_5, p5kbCert_c4_6, p5kbCert_c4_7, p5kbCert_c4_8, p5kbCert_c4_9, p5kbCert_c4_10, p5kbCert_c4_11, p5kbCert_c4_12, p5kbCert_c4_13, p5kbCert_c4_14, p5kbCert_c4_15, p5kbCert_c4_16, p5kbCert_c4_17, p5kbCert_c4_18, p5kbCert_c4_19, p5kbCert_c4_20, p5kbCert_c4_21, p5kbCert_c4_22, p5kbCert_c4_23]

end P5KBe

end GoldbergRevisited
