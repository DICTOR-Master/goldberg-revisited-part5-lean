module

public import GoldbergRevisited.P5KAc

@[expose] public section

/-!
# The further nine-faced space-filler 153-127, a Dirichlet region of the group I2_13, fills space (part 4)

Part 4 of the separation check of `p5kaCert` (module `P5KA`): copies 5 to 7.
-/

namespace GoldbergRevisited

open Set

section P5KAd


theorem p5kaCert_c5_10 : p5kaCert.sepCell ⟨5, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c5_11 : p5kaCert.sepCell ⟨5, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kaCert_row5 : p5kaCert.sepRow ⟨5, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5kaCert_c5_0, p5kaCert_c5_1, p5kaCert_c5_2, p5kaCert_c5_3, p5kaCert_c5_4, p5kaCert_c5_5, p5kaCert_c5_6, p5kaCert_c5_7, p5kaCert_c5_8, p5kaCert_c5_9, p5kaCert_c5_10, p5kaCert_c5_11]

theorem p5kaCert_tet5 : p5kaCert.tetRow ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c6_0 : p5kaCert.sepCell ⟨6, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c6_1 : p5kaCert.sepCell ⟨6, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c6_2 : p5kaCert.sepCell ⟨6, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c6_3 : p5kaCert.sepCell ⟨6, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c6_4 : p5kaCert.sepCell ⟨6, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c6_5 : p5kaCert.sepCell ⟨6, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c6_6 : p5kaCert.sepCell ⟨6, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c6_7 : p5kaCert.sepCell ⟨6, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c6_8 : p5kaCert.sepCell ⟨6, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c6_9 : p5kaCert.sepCell ⟨6, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c6_10 : p5kaCert.sepCell ⟨6, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c6_11 : p5kaCert.sepCell ⟨6, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kaCert_row6 : p5kaCert.sepRow ⟨6, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5kaCert_c6_0, p5kaCert_c6_1, p5kaCert_c6_2, p5kaCert_c6_3, p5kaCert_c6_4, p5kaCert_c6_5, p5kaCert_c6_6, p5kaCert_c6_7, p5kaCert_c6_8, p5kaCert_c6_9, p5kaCert_c6_10, p5kaCert_c6_11]

theorem p5kaCert_tet6 : p5kaCert.tetRow ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c7_0 : p5kaCert.sepCell ⟨7, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c7_1 : p5kaCert.sepCell ⟨7, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c7_2 : p5kaCert.sepCell ⟨7, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c7_3 : p5kaCert.sepCell ⟨7, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c7_4 : p5kaCert.sepCell ⟨7, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c7_5 : p5kaCert.sepCell ⟨7, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c7_6 : p5kaCert.sepCell ⟨7, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c7_7 : p5kaCert.sepCell ⟨7, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c7_8 : p5kaCert.sepCell ⟨7, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c7_9 : p5kaCert.sepCell ⟨7, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c7_10 : p5kaCert.sepCell ⟨7, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c7_11 : p5kaCert.sepCell ⟨7, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kaCert_row7 : p5kaCert.sepRow ⟨7, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5kaCert_c7_0, p5kaCert_c7_1, p5kaCert_c7_2, p5kaCert_c7_3, p5kaCert_c7_4, p5kaCert_c7_5, p5kaCert_c7_6, p5kaCert_c7_7, p5kaCert_c7_8, p5kaCert_c7_9, p5kaCert_c7_10, p5kaCert_c7_11]

theorem p5kaCert_tet7 : p5kaCert.tetRow ⟨7, by decide⟩ = true := by decide +kernel

end P5KAd

end GoldbergRevisited
