module

public import GoldbergRevisited.P5K27e

@[expose] public section

/-!
# Goldberg's 9-XXVII (Koch 9/12-2), a Dirichlet region of the group I-43m, fills space (part 6)

Part 6 of the separation check of `p5k27Cert` (module `P5K27`): copies 6 to 7.
-/

namespace GoldbergRevisited

open Set

section P5K27f


theorem p5k27Cert_c6_4 : p5k27Cert.sepCell ⟨6, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c6_5 : p5k27Cert.sepCell ⟨6, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c6_6 : p5k27Cert.sepCell ⟨6, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c6_7 : p5k27Cert.sepCell ⟨6, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c6_8 : p5k27Cert.sepCell ⟨6, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c6_9 : p5k27Cert.sepCell ⟨6, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c6_10 : p5k27Cert.sepCell ⟨6, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c6_11 : p5k27Cert.sepCell ⟨6, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_row6 : p5k27Cert.sepRow ⟨6, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5k27Cert_c6_0, p5k27Cert_c6_1, p5k27Cert_c6_2, p5k27Cert_c6_3, p5k27Cert_c6_4, p5k27Cert_c6_5, p5k27Cert_c6_6, p5k27Cert_c6_7, p5k27Cert_c6_8, p5k27Cert_c6_9, p5k27Cert_c6_10, p5k27Cert_c6_11]

theorem p5k27Cert_tet6 : p5k27Cert.tetRow ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c7_0 : p5k27Cert.sepCell ⟨7, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c7_1 : p5k27Cert.sepCell ⟨7, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c7_2 : p5k27Cert.sepCell ⟨7, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c7_3 : p5k27Cert.sepCell ⟨7, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c7_4 : p5k27Cert.sepCell ⟨7, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c7_5 : p5k27Cert.sepCell ⟨7, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c7_6 : p5k27Cert.sepCell ⟨7, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c7_7 : p5k27Cert.sepCell ⟨7, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c7_8 : p5k27Cert.sepCell ⟨7, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

end P5K27f

end GoldbergRevisited
