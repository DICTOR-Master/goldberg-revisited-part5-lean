module

public import GoldbergFurther.P5KBi

@[expose] public section

/-!
# The further nine-faced space-filler 252-38, a Dirichlet region of the group Pn-3m, fills space (part 10)

Part 10 of the separation check of `p5kbCert` (module `P5KB`): copies 9 to 10.
-/

namespace GoldbergRevisited

open Set

section P5KBj


theorem p5kbCert_c9_7 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_8 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_9 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_10 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_11 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_12 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_13 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_14 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_15 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_16 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_17 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_18 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_19 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_20 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_21 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_22 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c9_23 : p5kbCert.sepCell ⟨9, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kbCert_row9 : p5kbCert.sepRow ⟨9, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kbCert_c9_0, p5kbCert_c9_1, p5kbCert_c9_2, p5kbCert_c9_3, p5kbCert_c9_4, p5kbCert_c9_5, p5kbCert_c9_6, p5kbCert_c9_7, p5kbCert_c9_8, p5kbCert_c9_9, p5kbCert_c9_10, p5kbCert_c9_11, p5kbCert_c9_12, p5kbCert_c9_13, p5kbCert_c9_14, p5kbCert_c9_15, p5kbCert_c9_16, p5kbCert_c9_17, p5kbCert_c9_18, p5kbCert_c9_19, p5kbCert_c9_20, p5kbCert_c9_21, p5kbCert_c9_22, p5kbCert_c9_23]

theorem p5kbCert_tet9 : p5kbCert.tetRow ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c10_0 : p5kbCert.sepCell ⟨10, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c10_1 : p5kbCert.sepCell ⟨10, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c10_2 : p5kbCert.sepCell ⟨10, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c10_3 : p5kbCert.sepCell ⟨10, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c10_4 : p5kbCert.sepCell ⟨10, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c10_5 : p5kbCert.sepCell ⟨10, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c10_6 : p5kbCert.sepCell ⟨10, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c10_7 : p5kbCert.sepCell ⟨10, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c10_8 : p5kbCert.sepCell ⟨10, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

end P5KBj

end GoldbergRevisited
