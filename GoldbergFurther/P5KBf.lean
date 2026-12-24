module

public import GoldbergFurther.P5KBe

@[expose] public section

/-!
# The further nine-faced space-filler 252-38, a Dirichlet region of the group Pn-3m, fills space (part 6)

Part 6 of the separation check of `p5kbCert` (module `P5KB`): copies 4 to 6.
-/

namespace GoldbergRevisited

open Set

section P5KBf


theorem p5kbCert_tet4 : p5kbCert.tetRow ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_0 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_1 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_2 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_3 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_4 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_5 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_6 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_7 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_8 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_9 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_10 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_11 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_12 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_13 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_14 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_15 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_16 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_17 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_18 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_19 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_20 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_21 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_22 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c5_23 : p5kbCert.sepCell ⟨5, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kbCert_row5 : p5kbCert.sepRow ⟨5, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kbCert_c5_0, p5kbCert_c5_1, p5kbCert_c5_2, p5kbCert_c5_3, p5kbCert_c5_4, p5kbCert_c5_5, p5kbCert_c5_6, p5kbCert_c5_7, p5kbCert_c5_8, p5kbCert_c5_9, p5kbCert_c5_10, p5kbCert_c5_11, p5kbCert_c5_12, p5kbCert_c5_13, p5kbCert_c5_14, p5kbCert_c5_15, p5kbCert_c5_16, p5kbCert_c5_17, p5kbCert_c5_18, p5kbCert_c5_19, p5kbCert_c5_20, p5kbCert_c5_21, p5kbCert_c5_22, p5kbCert_c5_23]

theorem p5kbCert_tet5 : p5kbCert.tetRow ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_0 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

end P5KBf

end GoldbergRevisited
