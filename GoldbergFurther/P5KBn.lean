module

public import GoldbergFurther.P5KBm

@[expose] public section

/-!
# The further nine-faced space-filler 252-38, a Dirichlet region of the group Pn-3m, fills space (part 14)

Part 14 of the separation check of `p5kbCert` (module `P5KB`): copies 13 to 14.
-/

namespace GoldbergRevisited

open Set

section P5KBn


theorem p5kbCert_c13_15 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_16 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_17 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_18 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_19 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_20 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_21 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_22 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c13_23 : p5kbCert.sepCell ⟨13, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kbCert_row13 : p5kbCert.sepRow ⟨13, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kbCert_c13_0, p5kbCert_c13_1, p5kbCert_c13_2, p5kbCert_c13_3, p5kbCert_c13_4, p5kbCert_c13_5, p5kbCert_c13_6, p5kbCert_c13_7, p5kbCert_c13_8, p5kbCert_c13_9, p5kbCert_c13_10, p5kbCert_c13_11, p5kbCert_c13_12, p5kbCert_c13_13, p5kbCert_c13_14, p5kbCert_c13_15, p5kbCert_c13_16, p5kbCert_c13_17, p5kbCert_c13_18, p5kbCert_c13_19, p5kbCert_c13_20, p5kbCert_c13_21, p5kbCert_c13_22, p5kbCert_c13_23]

theorem p5kbCert_tet13 : p5kbCert.tetRow ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_0 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_1 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_2 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_3 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_4 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_5 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_6 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_7 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_8 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_9 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_10 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_11 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_12 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_13 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_14 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_15 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_16 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

end P5KBn

end GoldbergRevisited
