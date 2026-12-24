module

public import GoldbergFurther.P5KBn

@[expose] public section

/-!
# The further nine-faced space-filler 252-38, a Dirichlet region of the group Pn-3m, fills space (part 15)

Part 15 of the separation check of `p5kbCert` (module `P5KB`): copies 14 to 15.
-/

namespace GoldbergRevisited

open Set

section P5KBo


theorem p5kbCert_c14_17 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_18 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_19 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_20 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_21 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_22 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c14_23 : p5kbCert.sepCell ⟨14, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kbCert_row14 : p5kbCert.sepRow ⟨14, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kbCert_c14_0, p5kbCert_c14_1, p5kbCert_c14_2, p5kbCert_c14_3, p5kbCert_c14_4, p5kbCert_c14_5, p5kbCert_c14_6, p5kbCert_c14_7, p5kbCert_c14_8, p5kbCert_c14_9, p5kbCert_c14_10, p5kbCert_c14_11, p5kbCert_c14_12, p5kbCert_c14_13, p5kbCert_c14_14, p5kbCert_c14_15, p5kbCert_c14_16, p5kbCert_c14_17, p5kbCert_c14_18, p5kbCert_c14_19, p5kbCert_c14_20, p5kbCert_c14_21, p5kbCert_c14_22, p5kbCert_c14_23]

theorem p5kbCert_tet14 : p5kbCert.tetRow ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_0 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_1 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_2 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_3 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_4 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_5 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_6 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_7 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_8 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_9 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_10 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_11 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_12 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_13 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_14 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_15 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_16 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_17 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c15_18 : p5kbCert.sepCell ⟨15, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

end P5KBo

end GoldbergRevisited
