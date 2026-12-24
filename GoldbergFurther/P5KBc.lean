module

public import GoldbergFurther.P5KBb

@[expose] public section

/-!
# The further nine-faced space-filler 252-38, a Dirichlet region of the group Pn-3m, fills space (part 3)

Part 3 of the separation check of `p5kbCert` (module `P5KB`): copies 1 to 2.
-/

namespace GoldbergRevisited

open Set

section P5KBc


theorem p5kbCert_c1_18 : p5kbCert.sepCell ⟨1, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c1_19 : p5kbCert.sepCell ⟨1, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c1_20 : p5kbCert.sepCell ⟨1, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c1_21 : p5kbCert.sepCell ⟨1, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c1_22 : p5kbCert.sepCell ⟨1, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c1_23 : p5kbCert.sepCell ⟨1, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kbCert_row1 : p5kbCert.sepRow ⟨1, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kbCert_c1_0, p5kbCert_c1_1, p5kbCert_c1_2, p5kbCert_c1_3, p5kbCert_c1_4, p5kbCert_c1_5, p5kbCert_c1_6, p5kbCert_c1_7, p5kbCert_c1_8, p5kbCert_c1_9, p5kbCert_c1_10, p5kbCert_c1_11, p5kbCert_c1_12, p5kbCert_c1_13, p5kbCert_c1_14, p5kbCert_c1_15, p5kbCert_c1_16, p5kbCert_c1_17, p5kbCert_c1_18, p5kbCert_c1_19, p5kbCert_c1_20, p5kbCert_c1_21, p5kbCert_c1_22, p5kbCert_c1_23]

theorem p5kbCert_tet1 : p5kbCert.tetRow ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_0 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_1 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_2 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_3 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_4 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_5 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_6 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_7 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_8 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_9 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_10 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_11 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_12 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_13 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_14 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_15 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_16 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_17 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_18 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c2_19 : p5kbCert.sepCell ⟨2, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

end P5KBc

end GoldbergRevisited
