module

public import GoldbergFurther.P5KBf

@[expose] public section

/-!
# The further nine-faced space-filler 252-38, a Dirichlet region of the group Pn-3m, fills space (part 7)

Part 7 of the separation check of `p5kbCert` (module `P5KB`): copies 6 to 7.
-/

namespace GoldbergRevisited

open Set

section P5KBg


theorem p5kbCert_c6_1 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_2 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_3 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_4 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_5 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_6 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_7 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_8 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_9 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_10 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_11 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_12 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_13 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_14 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_15 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_16 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_17 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_18 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_19 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_20 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_21 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_22 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c6_23 : p5kbCert.sepCell ⟨6, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kbCert_row6 : p5kbCert.sepRow ⟨6, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kbCert_c6_0, p5kbCert_c6_1, p5kbCert_c6_2, p5kbCert_c6_3, p5kbCert_c6_4, p5kbCert_c6_5, p5kbCert_c6_6, p5kbCert_c6_7, p5kbCert_c6_8, p5kbCert_c6_9, p5kbCert_c6_10, p5kbCert_c6_11, p5kbCert_c6_12, p5kbCert_c6_13, p5kbCert_c6_14, p5kbCert_c6_15, p5kbCert_c6_16, p5kbCert_c6_17, p5kbCert_c6_18, p5kbCert_c6_19, p5kbCert_c6_20, p5kbCert_c6_21, p5kbCert_c6_22, p5kbCert_c6_23]

theorem p5kbCert_tet6 : p5kbCert.tetRow ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_0 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_1 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c7_2 : p5kbCert.sepCell ⟨7, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

end P5KBg

end GoldbergRevisited
