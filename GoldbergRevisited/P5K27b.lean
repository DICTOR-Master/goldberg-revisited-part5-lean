module

public import GoldbergRevisited.P5K27

@[expose] public section

/-!
# Goldberg's 9-XXVII (Koch 9/12-2), a Dirichlet region of the group I-43m, fills space (part 2)

Part 2 of the separation check of `p5k27Cert` (module `P5K27`): copies 0 to 2.
-/

namespace GoldbergRevisited

open Set

section P5K27b


theorem p5k27Cert_c0_10 : p5k27Cert.sepCell ⟨0, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c0_11 : p5k27Cert.sepCell ⟨0, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_row0 : p5k27Cert.sepRow ⟨0, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5k27Cert_c0_0, p5k27Cert_c0_1, p5k27Cert_c0_2, p5k27Cert_c0_3, p5k27Cert_c0_4, p5k27Cert_c0_5, p5k27Cert_c0_6, p5k27Cert_c0_7, p5k27Cert_c0_8, p5k27Cert_c0_9, p5k27Cert_c0_10, p5k27Cert_c0_11]

theorem p5k27Cert_tet0 : p5k27Cert.tetRow ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c1_0 : p5k27Cert.sepCell ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c1_1 : p5k27Cert.sepCell ⟨1, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c1_2 : p5k27Cert.sepCell ⟨1, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c1_3 : p5k27Cert.sepCell ⟨1, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c1_4 : p5k27Cert.sepCell ⟨1, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c1_5 : p5k27Cert.sepCell ⟨1, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c1_6 : p5k27Cert.sepCell ⟨1, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c1_7 : p5k27Cert.sepCell ⟨1, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c1_8 : p5k27Cert.sepCell ⟨1, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c1_9 : p5k27Cert.sepCell ⟨1, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c1_10 : p5k27Cert.sepCell ⟨1, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c1_11 : p5k27Cert.sepCell ⟨1, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_row1 : p5k27Cert.sepRow ⟨1, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5k27Cert_c1_0, p5k27Cert_c1_1, p5k27Cert_c1_2, p5k27Cert_c1_3, p5k27Cert_c1_4, p5k27Cert_c1_5, p5k27Cert_c1_6, p5k27Cert_c1_7, p5k27Cert_c1_8, p5k27Cert_c1_9, p5k27Cert_c1_10, p5k27Cert_c1_11]

theorem p5k27Cert_tet1 : p5k27Cert.tetRow ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c2_0 : p5k27Cert.sepCell ⟨2, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c2_1 : p5k27Cert.sepCell ⟨2, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end P5K27b

end GoldbergRevisited
