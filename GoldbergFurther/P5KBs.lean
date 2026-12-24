module

public import GoldbergFurther.P5KBr

@[expose] public section

/-!
# The further nine-faced space-filler 252-38, a Dirichlet region of the group Pn-3m, fills space (part 19)

Part 19 of the separation check of `p5kbCert` (module `P5KB`): copies 19 to 20.
-/

namespace GoldbergRevisited

open Set

section P5KBs


theorem p5kbCert_c19_0 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_1 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_2 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_3 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_4 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_5 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_6 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_7 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_8 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_9 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_10 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_11 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_12 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_13 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_14 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_15 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_16 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_17 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_18 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_19 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_20 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_21 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_22 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c19_23 : p5kbCert.sepCell ⟨19, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kbCert_row19 : p5kbCert.sepRow ⟨19, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kbCert_c19_0, p5kbCert_c19_1, p5kbCert_c19_2, p5kbCert_c19_3, p5kbCert_c19_4, p5kbCert_c19_5, p5kbCert_c19_6, p5kbCert_c19_7, p5kbCert_c19_8, p5kbCert_c19_9, p5kbCert_c19_10, p5kbCert_c19_11, p5kbCert_c19_12, p5kbCert_c19_13, p5kbCert_c19_14, p5kbCert_c19_15, p5kbCert_c19_16, p5kbCert_c19_17, p5kbCert_c19_18, p5kbCert_c19_19, p5kbCert_c19_20, p5kbCert_c19_21, p5kbCert_c19_22, p5kbCert_c19_23]

theorem p5kbCert_tet19 : p5kbCert.tetRow ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c20_0 : p5kbCert.sepCell ⟨20, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c20_1 : p5kbCert.sepCell ⟨20, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end P5KBs

end GoldbergRevisited
