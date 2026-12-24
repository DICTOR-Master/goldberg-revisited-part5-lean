module

public import GoldbergRevisited.P5K27d

@[expose] public section

/-!
# Goldberg's 9-XXVII (Koch 9/12-2), a Dirichlet region of the group I-43m, fills space (part 5)

Part 5 of the separation check of `p5k27Cert` (module `P5K27`): copies 4 to 6.
-/

namespace GoldbergRevisited

open Set

section P5K27e


theorem p5k27Cert_tet4 : p5k27Cert.tetRow ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c5_0 : p5k27Cert.sepCell ⟨5, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c5_1 : p5k27Cert.sepCell ⟨5, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c5_2 : p5k27Cert.sepCell ⟨5, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c5_3 : p5k27Cert.sepCell ⟨5, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c5_4 : p5k27Cert.sepCell ⟨5, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c5_5 : p5k27Cert.sepCell ⟨5, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c5_6 : p5k27Cert.sepCell ⟨5, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c5_7 : p5k27Cert.sepCell ⟨5, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c5_8 : p5k27Cert.sepCell ⟨5, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c5_9 : p5k27Cert.sepCell ⟨5, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c5_10 : p5k27Cert.sepCell ⟨5, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c5_11 : p5k27Cert.sepCell ⟨5, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_row5 : p5k27Cert.sepRow ⟨5, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5k27Cert_c5_0, p5k27Cert_c5_1, p5k27Cert_c5_2, p5k27Cert_c5_3, p5k27Cert_c5_4, p5k27Cert_c5_5, p5k27Cert_c5_6, p5k27Cert_c5_7, p5k27Cert_c5_8, p5k27Cert_c5_9, p5k27Cert_c5_10, p5k27Cert_c5_11]

theorem p5k27Cert_tet5 : p5k27Cert.tetRow ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c6_0 : p5k27Cert.sepCell ⟨6, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c6_1 : p5k27Cert.sepCell ⟨6, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c6_2 : p5k27Cert.sepCell ⟨6, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c6_3 : p5k27Cert.sepCell ⟨6, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

end P5K27e

end GoldbergRevisited
