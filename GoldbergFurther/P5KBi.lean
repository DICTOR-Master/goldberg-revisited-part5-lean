module

public import GoldbergFurther.P5KBh

@[expose] public section

/-!
# The further nine-faced space-filler 252-38, a Dirichlet region of the group Pn-3m, fills space (part 9)

Part 9 of the separation check of `p5kbCert` (module `P5KB`): copies 8 to 9.
-/

namespace GoldbergRevisited

open Set

section P5KBi


theorem p5kbCert_c8_5 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_6 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_7 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_8 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_9 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_10 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_11 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_12 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_13 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_14 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_15 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_16 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_17 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_18 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_19 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_20 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_21 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_22 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c8_23 : p5kbCert.sepCell ⟨8, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kbCert_row8 : p5kbCert.sepRow ⟨8, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kbCert_c8_0, p5kbCert_c8_1, p5kbCert_c8_2, p5kbCert_c8_3, p5kbCert_c8_4, p5kbCert_c8_5, p5kbCert_c8_6, p5kbCert_c8_7, p5kbCert_c8_8, p5kbCert_c8_9, p5kbCert_c8_10, p5kbCert_c8_11, p5kbCert_c8_12, p5kbCert_c8_13, p5kbCert_c8_14, p5kbCert_c8_15, p5kbCert_c8_16, p5kbCert_c8_17, p5kbCert_c8_18, p5kbCert_c8_19, p5kbCert_c8_20, p5kbCert_c8_21, p5kbCert_c8_22, p5kbCert_c8_23]

theorem p5kbCert_tet8 : p5kbCert.tetRow ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_0 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_1 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_2 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_3 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_4 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_5 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_6 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

end P5KBi

end GoldbergRevisited
