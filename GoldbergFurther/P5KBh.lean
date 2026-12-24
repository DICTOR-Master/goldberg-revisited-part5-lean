module

public import GoldbergFurther.P5KBg

@[expose] public section

/-!
# The further nine-faced space-filler 252-38, a Dirichlet region of the group Pn-3m, fills space (part 8)

Part 8 of the separation check of `p5kbCert` (module `P5KB`): copies 7 to 8.
-/

namespace GoldbergRevisited

open Set

section P5KBh


theorem p5kbCert_c7_3 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_4 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_5 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_6 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_7 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_8 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_9 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_10 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_11 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_12 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_13 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_14 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_15 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_16 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_17 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_18 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_19 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_20 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_21 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_22 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_23 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kbCert_row7 : p5kbCert.sepRow ⟨7, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kbCert_c7_0, p5kbCert_c7_1, p5kbCert_c7_2, p5kbCert_c7_3, p5kbCert_c7_4, p5kbCert_c7_5, p5kbCert_c7_6, p5kbCert_c7_7, p5kbCert_c7_8, p5kbCert_c7_9, p5kbCert_c7_10, p5kbCert_c7_11, p5kbCert_c7_12, p5kbCert_c7_13, p5kbCert_c7_14, p5kbCert_c7_15, p5kbCert_c7_16, p5kbCert_c7_17, p5kbCert_c7_18, p5kbCert_c7_19, p5kbCert_c7_20, p5kbCert_c7_21, p5kbCert_c7_22, p5kbCert_c7_23]

theorem p5kbCert_tet7 : p5kbCert.tetRow ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_0 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_1 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_2 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_3 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_4 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

end P5KBh

end GoldbergRevisited
