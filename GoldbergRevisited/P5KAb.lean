module

public import GoldbergRevisited.P5KA

@[expose] public section

/-!
# The further nine-faced space-filler 153-127, a Dirichlet region of the group I2_13, fills space (part 2)

Part 2 of the separation check of `p5kaCert` (module `P5KA`): copies 1 to 3.
-/

namespace GoldbergRevisited

open Set

section P5KAb


theorem p5kaCert_c1_4 : p5kaCert.sepCell ⟨1, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c1_5 : p5kaCert.sepCell ⟨1, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c1_6 : p5kaCert.sepCell ⟨1, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c1_7 : p5kaCert.sepCell ⟨1, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c1_8 : p5kaCert.sepCell ⟨1, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c1_9 : p5kaCert.sepCell ⟨1, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c1_10 : p5kaCert.sepCell ⟨1, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c1_11 : p5kaCert.sepCell ⟨1, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kaCert_row1 : p5kaCert.sepRow ⟨1, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5kaCert_c1_0, p5kaCert_c1_1, p5kaCert_c1_2, p5kaCert_c1_3, p5kaCert_c1_4, p5kaCert_c1_5, p5kaCert_c1_6, p5kaCert_c1_7, p5kaCert_c1_8, p5kaCert_c1_9, p5kaCert_c1_10, p5kaCert_c1_11]

theorem p5kaCert_tet1 : p5kaCert.tetRow ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c2_0 : p5kaCert.sepCell ⟨2, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c2_1 : p5kaCert.sepCell ⟨2, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c2_2 : p5kaCert.sepCell ⟨2, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c2_3 : p5kaCert.sepCell ⟨2, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c2_4 : p5kaCert.sepCell ⟨2, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c2_5 : p5kaCert.sepCell ⟨2, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c2_6 : p5kaCert.sepCell ⟨2, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c2_7 : p5kaCert.sepCell ⟨2, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c2_8 : p5kaCert.sepCell ⟨2, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c2_9 : p5kaCert.sepCell ⟨2, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c2_10 : p5kaCert.sepCell ⟨2, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c2_11 : p5kaCert.sepCell ⟨2, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kaCert_row2 : p5kaCert.sepRow ⟨2, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5kaCert_c2_0, p5kaCert_c2_1, p5kaCert_c2_2, p5kaCert_c2_3, p5kaCert_c2_4, p5kaCert_c2_5, p5kaCert_c2_6, p5kaCert_c2_7, p5kaCert_c2_8, p5kaCert_c2_9, p5kaCert_c2_10, p5kaCert_c2_11]

theorem p5kaCert_tet2 : p5kaCert.tetRow ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c3_0 : p5kaCert.sepCell ⟨3, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c3_1 : p5kaCert.sepCell ⟨3, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c3_2 : p5kaCert.sepCell ⟨3, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c3_3 : p5kaCert.sepCell ⟨3, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c3_4 : p5kaCert.sepCell ⟨3, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c3_5 : p5kaCert.sepCell ⟨3, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c3_6 : p5kaCert.sepCell ⟨3, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

end P5KAb

end GoldbergRevisited
