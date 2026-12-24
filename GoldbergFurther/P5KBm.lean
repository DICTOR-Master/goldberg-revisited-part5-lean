module

public import GoldbergFurther.P5KBl

@[expose] public section

/-!
# The further nine-faced space-filler 252-38, a Dirichlet region of the group Pn-3m, fills space (part 13)

Part 13 of the separation check of `p5kbCert` (module `P5KB`): copies 12 to 13.
-/

namespace GoldbergRevisited

open Set

section P5KBm


theorem p5kbCert_c12_13 : p5kbCert.sepCell ⟨12, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c12_14 : p5kbCert.sepCell ⟨12, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c12_15 : p5kbCert.sepCell ⟨12, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c12_16 : p5kbCert.sepCell ⟨12, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c12_17 : p5kbCert.sepCell ⟨12, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c12_18 : p5kbCert.sepCell ⟨12, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c12_19 : p5kbCert.sepCell ⟨12, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c12_20 : p5kbCert.sepCell ⟨12, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c12_21 : p5kbCert.sepCell ⟨12, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c12_22 : p5kbCert.sepCell ⟨12, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c12_23 : p5kbCert.sepCell ⟨12, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kbCert_row12 : p5kbCert.sepRow ⟨12, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kbCert_c12_0, p5kbCert_c12_1, p5kbCert_c12_2, p5kbCert_c12_3, p5kbCert_c12_4, p5kbCert_c12_5, p5kbCert_c12_6, p5kbCert_c12_7, p5kbCert_c12_8, p5kbCert_c12_9, p5kbCert_c12_10, p5kbCert_c12_11, p5kbCert_c12_12, p5kbCert_c12_13, p5kbCert_c12_14, p5kbCert_c12_15, p5kbCert_c12_16, p5kbCert_c12_17, p5kbCert_c12_18, p5kbCert_c12_19, p5kbCert_c12_20, p5kbCert_c12_21, p5kbCert_c12_22, p5kbCert_c12_23]

theorem p5kbCert_tet12 : p5kbCert.tetRow ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_0 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_1 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_2 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_3 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_4 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_5 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_6 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_7 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_8 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_9 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_10 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_11 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_12 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_13 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_14 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

end P5KBm

end GoldbergRevisited
