module

public import GoldbergRevisited.P5K27c

@[expose] public section

/-!
# Goldberg's 9-XXVII (Koch 9/12-2), a Dirichlet region of the group I-43m, fills space (part 4)

Part 4 of the separation check of `p5k27Cert` (module `P5K27`): copies 3 to 4.
-/

namespace GoldbergRevisited

open Set

section P5K27d


theorem p5k27Cert_c3_7 : p5k27Cert.sepCell ⟨3, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c3_8 : p5k27Cert.sepCell ⟨3, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c3_9 : p5k27Cert.sepCell ⟨3, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c3_10 : p5k27Cert.sepCell ⟨3, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c3_11 : p5k27Cert.sepCell ⟨3, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_row3 : p5k27Cert.sepRow ⟨3, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5k27Cert_c3_0, p5k27Cert_c3_1, p5k27Cert_c3_2, p5k27Cert_c3_3, p5k27Cert_c3_4, p5k27Cert_c3_5, p5k27Cert_c3_6, p5k27Cert_c3_7, p5k27Cert_c3_8, p5k27Cert_c3_9, p5k27Cert_c3_10, p5k27Cert_c3_11]

theorem p5k27Cert_tet3 : p5k27Cert.tetRow ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c4_0 : p5k27Cert.sepCell ⟨4, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c4_1 : p5k27Cert.sepCell ⟨4, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c4_2 : p5k27Cert.sepCell ⟨4, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c4_3 : p5k27Cert.sepCell ⟨4, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c4_4 : p5k27Cert.sepCell ⟨4, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c4_5 : p5k27Cert.sepCell ⟨4, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c4_6 : p5k27Cert.sepCell ⟨4, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c4_7 : p5k27Cert.sepCell ⟨4, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c4_8 : p5k27Cert.sepCell ⟨4, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c4_9 : p5k27Cert.sepCell ⟨4, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c4_10 : p5k27Cert.sepCell ⟨4, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c4_11 : p5k27Cert.sepCell ⟨4, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_row4 : p5k27Cert.sepRow ⟨4, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5k27Cert_c4_0, p5k27Cert_c4_1, p5k27Cert_c4_2, p5k27Cert_c4_3, p5k27Cert_c4_4, p5k27Cert_c4_5, p5k27Cert_c4_6, p5k27Cert_c4_7, p5k27Cert_c4_8, p5k27Cert_c4_9, p5k27Cert_c4_10, p5k27Cert_c4_11]

end P5K27d

end GoldbergRevisited
