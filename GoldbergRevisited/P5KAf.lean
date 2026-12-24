module

public import GoldbergRevisited.P5KAe

@[expose] public section

/-!
# The further nine-faced space-filler 153-127, a Dirichlet region of the group I2_13, fills space (part 6)

Part 6 of the separation check of `p5kaCert` (module `P5KA`): copies 10 to 11; the certificate checks, and the theorem.
-/

namespace GoldbergRevisited

open Set

section P5KAf


theorem p5kaCert_c10_3 : p5kaCert.sepCell ⟨10, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c10_4 : p5kaCert.sepCell ⟨10, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c10_5 : p5kaCert.sepCell ⟨10, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c10_6 : p5kaCert.sepCell ⟨10, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c10_7 : p5kaCert.sepCell ⟨10, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c10_8 : p5kaCert.sepCell ⟨10, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c10_9 : p5kaCert.sepCell ⟨10, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c10_10 : p5kaCert.sepCell ⟨10, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c10_11 : p5kaCert.sepCell ⟨10, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kaCert_row10 : p5kaCert.sepRow ⟨10, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5kaCert_c10_0, p5kaCert_c10_1, p5kaCert_c10_2, p5kaCert_c10_3, p5kaCert_c10_4, p5kaCert_c10_5, p5kaCert_c10_6, p5kaCert_c10_7, p5kaCert_c10_8, p5kaCert_c10_9, p5kaCert_c10_10, p5kaCert_c10_11]

theorem p5kaCert_tet10 : p5kaCert.tetRow ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c11_0 : p5kaCert.sepCell ⟨11, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c11_1 : p5kaCert.sepCell ⟨11, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c11_2 : p5kaCert.sepCell ⟨11, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c11_3 : p5kaCert.sepCell ⟨11, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c11_4 : p5kaCert.sepCell ⟨11, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c11_5 : p5kaCert.sepCell ⟨11, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c11_6 : p5kaCert.sepCell ⟨11, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c11_7 : p5kaCert.sepCell ⟨11, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c11_8 : p5kaCert.sepCell ⟨11, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c11_9 : p5kaCert.sepCell ⟨11, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c11_10 : p5kaCert.sepCell ⟨11, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c11_11 : p5kaCert.sepCell ⟨11, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kaCert_row11 : p5kaCert.sepRow ⟨11, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5kaCert_c11_0, p5kaCert_c11_1, p5kaCert_c11_2, p5kaCert_c11_3, p5kaCert_c11_4, p5kaCert_c11_5, p5kaCert_c11_6, p5kaCert_c11_7, p5kaCert_c11_8, p5kaCert_c11_9, p5kaCert_c11_10, p5kaCert_c11_11]

theorem p5kaCert_tet11 : p5kaCert.tetRow ⟨11, by decide⟩ = true := by decide +kernel

theorem p5ka_rest_of {c : Cert} (h : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.volOK) = true)
    (ht : c.tetSepOK = true) : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.tetSepOK && c.volOK) = true := by
  simp only [Bool.and_eq_true] at h ⊢
  tauto

theorem p5kaCert_rest : (p5kaCert.orthoOK && p5kaCert.normalsOK && p5kaCert.detOK && p5kaCert.tetsIdxOK &&
    p5kaCert.tetSepOK && p5kaCert.volOK) = true :=
  p5ka_rest_of p5kaCert_rest0 (Cert.tetSepOK_of fun ⟨i, hi⟩ => by
    have hi' : i < 12 := hi
    interval_cases i
    exacts [p5kaCert_tet0, p5kaCert_tet1, p5kaCert_tet2, p5kaCert_tet3, p5kaCert_tet4, p5kaCert_tet5, p5kaCert_tet6, p5kaCert_tet7, p5kaCert_tet8, p5kaCert_tet9, p5kaCert_tet10, p5kaCert_tet11])

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5kaCert_check : p5kaCert.check = true :=
  Cert.check_of_parts p5kaCert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5kaCert_reach0, p5kaCert_reach1, p5kaCert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 12 := hi
      interval_cases i
      exacts [p5kaCert_row0, p5kaCert_row1, p5kaCert_row2, p5kaCert_row3, p5kaCert_row4, p5kaCert_row5, p5kaCert_row6, p5kaCert_row7, p5kaCert_row8, p5kaCert_row9, p5kaCert_row10, p5kaCert_row11])

/-- **the further nine-faced space-filler 153-127**: the Dirichlet region of the point `(0, 0, 1/8)` in its orbit under I2_13 (153-127, 17 edges) -/
def ennea153_127 : Set Space := convexHull ℝ {!₂[(-1/3), (-1/6), (1/6)], !₂[(-5/16), 0, (1/4)], !₂[(-1/4), (-1/4), (1/4)], !₂[(-1/4), (-3/16), 0], !₂[(-1/4), 0, 0], !₂[(-1/4), (1/4), (1/4)], !₂[(-1/6), (-1/6), (-1/6)], !₂[0, (-1/4), 0], !₂[(1/4), (-1/4), (1/4)], !₂[(1/4), (1/4), (1/4)]}

theorem p5kaCert_piece : p5kaCert.piece = ennea153_127 := by
  rw [Cert.piece, hullL, ennea153_127]
  congr 1
  simp only [p5kaCert, p5kaCorners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **the region 153-127 fills space** -/
theorem ennea153_127_fillsSpace : FillsSpace ennea153_127 := p5kaCert_piece ▸ Cert.fillsSpace p5kaCert_check

end P5KAf

end GoldbergRevisited
