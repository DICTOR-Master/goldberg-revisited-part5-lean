module

public import GoldbergRevisited.P5K27h

@[expose] public section

/-!
# Goldberg's 9-XXVII (Koch 9/12-2), a Dirichlet region of the group I-43m, fills space (part 9)

Part 9 of the separation check of `p5k27Cert` (module `P5K27`): copies 10 to 11.
-/

namespace GoldbergRevisited

open Set

section P5K27i


theorem p5k27Cert_c10_6 : p5k27Cert.sepCell ⟨10, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c10_7 : p5k27Cert.sepCell ⟨10, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c10_8 : p5k27Cert.sepCell ⟨10, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c10_9 : p5k27Cert.sepCell ⟨10, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c10_10 : p5k27Cert.sepCell ⟨10, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c10_11 : p5k27Cert.sepCell ⟨10, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_row10 : p5k27Cert.sepRow ⟨10, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5k27Cert_c10_0, p5k27Cert_c10_1, p5k27Cert_c10_2, p5k27Cert_c10_3, p5k27Cert_c10_4, p5k27Cert_c10_5, p5k27Cert_c10_6, p5k27Cert_c10_7, p5k27Cert_c10_8, p5k27Cert_c10_9, p5k27Cert_c10_10, p5k27Cert_c10_11]

theorem p5k27Cert_tet10 : p5k27Cert.tetRow ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c11_0 : p5k27Cert.sepCell ⟨11, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c11_1 : p5k27Cert.sepCell ⟨11, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c11_2 : p5k27Cert.sepCell ⟨11, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c11_3 : p5k27Cert.sepCell ⟨11, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c11_4 : p5k27Cert.sepCell ⟨11, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c11_5 : p5k27Cert.sepCell ⟨11, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c11_6 : p5k27Cert.sepCell ⟨11, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c11_7 : p5k27Cert.sepCell ⟨11, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c11_8 : p5k27Cert.sepCell ⟨11, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c11_9 : p5k27Cert.sepCell ⟨11, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c11_10 : p5k27Cert.sepCell ⟨11, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

end P5K27i

end GoldbergRevisited
