module

public import GoldbergRevisited.P5KAb

@[expose] public section

/-!
# The further nine-faced space-filler 153-127, a Dirichlet region of the group I2_13, fills space (part 3)

Part 3 of the separation check of `p5kaCert` (module `P5KA`): copies 3 to 5.
-/

namespace GoldbergRevisited

open Set

section P5KAc


theorem p5kaCert_c3_7 : p5kaCert.sepCell ⟨3, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c3_8 : p5kaCert.sepCell ⟨3, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c3_9 : p5kaCert.sepCell ⟨3, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c3_10 : p5kaCert.sepCell ⟨3, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c3_11 : p5kaCert.sepCell ⟨3, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kaCert_row3 : p5kaCert.sepRow ⟨3, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5kaCert_c3_0, p5kaCert_c3_1, p5kaCert_c3_2, p5kaCert_c3_3, p5kaCert_c3_4, p5kaCert_c3_5, p5kaCert_c3_6, p5kaCert_c3_7, p5kaCert_c3_8, p5kaCert_c3_9, p5kaCert_c3_10, p5kaCert_c3_11]

theorem p5kaCert_tet3 : p5kaCert.tetRow ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c4_0 : p5kaCert.sepCell ⟨4, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c4_1 : p5kaCert.sepCell ⟨4, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c4_2 : p5kaCert.sepCell ⟨4, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c4_3 : p5kaCert.sepCell ⟨4, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c4_4 : p5kaCert.sepCell ⟨4, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c4_5 : p5kaCert.sepCell ⟨4, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c4_6 : p5kaCert.sepCell ⟨4, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c4_7 : p5kaCert.sepCell ⟨4, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c4_8 : p5kaCert.sepCell ⟨4, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c4_9 : p5kaCert.sepCell ⟨4, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c4_10 : p5kaCert.sepCell ⟨4, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c4_11 : p5kaCert.sepCell ⟨4, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kaCert_row4 : p5kaCert.sepRow ⟨4, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5kaCert_c4_0, p5kaCert_c4_1, p5kaCert_c4_2, p5kaCert_c4_3, p5kaCert_c4_4, p5kaCert_c4_5, p5kaCert_c4_6, p5kaCert_c4_7, p5kaCert_c4_8, p5kaCert_c4_9, p5kaCert_c4_10, p5kaCert_c4_11]

theorem p5kaCert_tet4 : p5kaCert.tetRow ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c5_0 : p5kaCert.sepCell ⟨5, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c5_1 : p5kaCert.sepCell ⟨5, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c5_2 : p5kaCert.sepCell ⟨5, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c5_3 : p5kaCert.sepCell ⟨5, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c5_4 : p5kaCert.sepCell ⟨5, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c5_5 : p5kaCert.sepCell ⟨5, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c5_6 : p5kaCert.sepCell ⟨5, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c5_7 : p5kaCert.sepCell ⟨5, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c5_8 : p5kaCert.sepCell ⟨5, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c5_9 : p5kaCert.sepCell ⟨5, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

end P5KAc

end GoldbergRevisited
