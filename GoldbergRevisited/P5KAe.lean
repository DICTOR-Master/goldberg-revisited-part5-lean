module

public import GoldbergRevisited.P5KAd

@[expose] public section

/-!
# The further nine-faced space-filler 153-127, a Dirichlet region of the group I2_13, fills space (part 5)

Part 5 of the separation check of `p5kaCert` (module `P5KA`): copies 8 to 10.
-/

namespace GoldbergRevisited

open Set

section P5KAe


theorem p5kaCert_c8_0 : p5kaCert.sepCell ⟨8, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c8_1 : p5kaCert.sepCell ⟨8, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c8_2 : p5kaCert.sepCell ⟨8, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c8_3 : p5kaCert.sepCell ⟨8, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c8_4 : p5kaCert.sepCell ⟨8, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c8_5 : p5kaCert.sepCell ⟨8, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c8_6 : p5kaCert.sepCell ⟨8, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c8_7 : p5kaCert.sepCell ⟨8, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c8_8 : p5kaCert.sepCell ⟨8, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c8_9 : p5kaCert.sepCell ⟨8, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c8_10 : p5kaCert.sepCell ⟨8, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c8_11 : p5kaCert.sepCell ⟨8, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kaCert_row8 : p5kaCert.sepRow ⟨8, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5kaCert_c8_0, p5kaCert_c8_1, p5kaCert_c8_2, p5kaCert_c8_3, p5kaCert_c8_4, p5kaCert_c8_5, p5kaCert_c8_6, p5kaCert_c8_7, p5kaCert_c8_8, p5kaCert_c8_9, p5kaCert_c8_10, p5kaCert_c8_11]

theorem p5kaCert_tet8 : p5kaCert.tetRow ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c9_0 : p5kaCert.sepCell ⟨9, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c9_1 : p5kaCert.sepCell ⟨9, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c9_2 : p5kaCert.sepCell ⟨9, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c9_3 : p5kaCert.sepCell ⟨9, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c9_4 : p5kaCert.sepCell ⟨9, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c9_5 : p5kaCert.sepCell ⟨9, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c9_6 : p5kaCert.sepCell ⟨9, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c9_7 : p5kaCert.sepCell ⟨9, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c9_8 : p5kaCert.sepCell ⟨9, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c9_9 : p5kaCert.sepCell ⟨9, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c9_10 : p5kaCert.sepCell ⟨9, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c9_11 : p5kaCert.sepCell ⟨9, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kaCert_row9 : p5kaCert.sepRow ⟨9, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5kaCert_c9_0, p5kaCert_c9_1, p5kaCert_c9_2, p5kaCert_c9_3, p5kaCert_c9_4, p5kaCert_c9_5, p5kaCert_c9_6, p5kaCert_c9_7, p5kaCert_c9_8, p5kaCert_c9_9, p5kaCert_c9_10, p5kaCert_c9_11]

theorem p5kaCert_tet9 : p5kaCert.tetRow ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c10_0 : p5kaCert.sepCell ⟨10, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c10_1 : p5kaCert.sepCell ⟨10, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c10_2 : p5kaCert.sepCell ⟨10, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

end P5KAe

end GoldbergRevisited
