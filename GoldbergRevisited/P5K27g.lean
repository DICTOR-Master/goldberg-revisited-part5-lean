module

public import GoldbergRevisited.P5K27f

@[expose] public section

/-!
# Goldberg's 9-XXVII (Koch 9/12-2), a Dirichlet region of the group I-43m, fills space (part 7)

Part 7 of the separation check of `p5k27Cert` (module `P5K27`): copies 7 to 9.
-/

namespace GoldbergRevisited

open Set

section P5K27g


theorem p5k27Cert_c7_9 : p5k27Cert.sepCell ⟨7, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c7_10 : p5k27Cert.sepCell ⟨7, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c7_11 : p5k27Cert.sepCell ⟨7, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_row7 : p5k27Cert.sepRow ⟨7, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5k27Cert_c7_0, p5k27Cert_c7_1, p5k27Cert_c7_2, p5k27Cert_c7_3, p5k27Cert_c7_4, p5k27Cert_c7_5, p5k27Cert_c7_6, p5k27Cert_c7_7, p5k27Cert_c7_8, p5k27Cert_c7_9, p5k27Cert_c7_10, p5k27Cert_c7_11]

theorem p5k27Cert_tet7 : p5k27Cert.tetRow ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c8_0 : p5k27Cert.sepCell ⟨8, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c8_1 : p5k27Cert.sepCell ⟨8, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c8_2 : p5k27Cert.sepCell ⟨8, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c8_3 : p5k27Cert.sepCell ⟨8, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c8_4 : p5k27Cert.sepCell ⟨8, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c8_5 : p5k27Cert.sepCell ⟨8, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c8_6 : p5k27Cert.sepCell ⟨8, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c8_7 : p5k27Cert.sepCell ⟨8, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c8_8 : p5k27Cert.sepCell ⟨8, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c8_9 : p5k27Cert.sepCell ⟨8, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c8_10 : p5k27Cert.sepCell ⟨8, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c8_11 : p5k27Cert.sepCell ⟨8, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_row8 : p5k27Cert.sepRow ⟨8, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5k27Cert_c8_0, p5k27Cert_c8_1, p5k27Cert_c8_2, p5k27Cert_c8_3, p5k27Cert_c8_4, p5k27Cert_c8_5, p5k27Cert_c8_6, p5k27Cert_c8_7, p5k27Cert_c8_8, p5k27Cert_c8_9, p5k27Cert_c8_10, p5k27Cert_c8_11]

theorem p5k27Cert_tet8 : p5k27Cert.tetRow ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c9_0 : p5k27Cert.sepCell ⟨9, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

end P5K27g

end GoldbergRevisited
