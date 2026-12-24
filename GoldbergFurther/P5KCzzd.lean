module

public import GoldbergFurther.P5KCzzc

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 55)

Part 55 of the separation check of `p5kcCert` (module `P5KC`): copies 23 to 23; the certificate checks, and the theorem.
-/

namespace GoldbergRevisited

open Set

section P5KCzzd


theorem p5kcCert_c23_14 : p5kcCert.sepCell ⟨23, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c23_15 : p5kcCert.sepCell ⟨23, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c23_16 : p5kcCert.sepCell ⟨23, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c23_17 : p5kcCert.sepCell ⟨23, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c23_18 : p5kcCert.sepCell ⟨23, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c23_19 : p5kcCert.sepCell ⟨23, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c23_20 : p5kcCert.sepCell ⟨23, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c23_21 : p5kcCert.sepCell ⟨23, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c23_22 : p5kcCert.sepCell ⟨23, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c23_23 : p5kcCert.sepCell ⟨23, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kcCert_row23 : p5kcCert.sepRow ⟨23, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kcCert_c23_0, p5kcCert_c23_1, p5kcCert_c23_2, p5kcCert_c23_3, p5kcCert_c23_4, p5kcCert_c23_5, p5kcCert_c23_6, p5kcCert_c23_7, p5kcCert_c23_8, p5kcCert_c23_9, p5kcCert_c23_10, p5kcCert_c23_11, p5kcCert_c23_12, p5kcCert_c23_13, p5kcCert_c23_14, p5kcCert_c23_15, p5kcCert_c23_16, p5kcCert_c23_17, p5kcCert_c23_18, p5kcCert_c23_19, p5kcCert_c23_20, p5kcCert_c23_21, p5kcCert_c23_22, p5kcCert_c23_23]

theorem p5kcCert_tet23 : p5kcCert.tetRow ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kc_rest_of {c : Cert} (h : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.volOK) = true)
    (ht : c.tetSepOK = true) : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.tetSepOK && c.volOK) = true := by
  simp only [Bool.and_eq_true] at h ⊢
  tauto

theorem p5kcCert_rest : (p5kcCert.orthoOK && p5kcCert.normalsOK && p5kcCert.detOK && p5kcCert.tetsIdxOK &&
    p5kcCert.tetSepOK && p5kcCert.volOK) = true :=
  p5kc_rest_of p5kcCert_rest0 (Cert.tetSepOK_of fun ⟨i, hi⟩ => by
    have hi' : i < 24 := hi
    interval_cases i
    exacts [p5kcCert_tet0, p5kcCert_tet1, p5kcCert_tet2, p5kcCert_tet3, p5kcCert_tet4, p5kcCert_tet5, p5kcCert_tet6, p5kcCert_tet7, p5kcCert_tet8, p5kcCert_tet9, p5kcCert_tet10, p5kcCert_tet11, p5kcCert_tet12, p5kcCert_tet13, p5kcCert_tet14, p5kcCert_tet15, p5kcCert_tet16, p5kcCert_tet17, p5kcCert_tet18, p5kcCert_tet19, p5kcCert_tet20, p5kcCert_tet21, p5kcCert_tet22, p5kcCert_tet23])

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5kcCert_check : p5kcCert.check = true :=
  Cert.check_of_parts p5kcCert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5kcCert_reach0, p5kcCert_reach1, p5kcCert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 24 := hi
      interval_cases i
      exacts [p5kcCert_row0, p5kcCert_row1, p5kcCert_row2, p5kcCert_row3, p5kcCert_row4, p5kcCert_row5, p5kcCert_row6, p5kcCert_row7, p5kcCert_row8, p5kcCert_row9, p5kcCert_row10, p5kcCert_row11, p5kcCert_row12, p5kcCert_row13, p5kcCert_row14, p5kcCert_row15, p5kcCert_row16, p5kcCert_row17, p5kcCert_row18, p5kcCert_row19, p5kcCert_row20, p5kcCert_row21, p5kcCert_row22, p5kcCert_row23])

/-- **the further nine-faced space-filler 1125-127**: the Dirichlet region of the point `(1/24, 7/24, 5/12)` in its orbit under I432 (1125-127, 17 edges) -/
def ennea1125_127 : Set Space := convexHull ℝ {!₂[(-3/20), (1/4), (7/20)], !₂[(-3/23), (8/23), (10/23)], !₂[(-3/46), (7/46), (17/46)], !₂[0, 0, 0], !₂[0, (1/4), (1/2)], !₂[0, (1/2), (1/2)], !₂[(3/23), (8/23), (13/23)], !₂[(3/23), (10/23), (8/23)], !₂[(3/20), (7/20), (1/4)], !₂[(1/2), (1/2), (1/2)]}

theorem p5kcCert_piece : p5kcCert.piece = ennea1125_127 := by
  rw [Cert.piece, hullL, ennea1125_127]
  congr 1
  show cornerSet p5kcCorners = _
  simp only [p5kcCorners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **the region 1125-127 fills space** -/
theorem ennea1125_127_fillsSpace : FillsSpace ennea1125_127 := p5kcCert_piece ▸ Cert.fillsSpace p5kcCert_check

end P5KCzzd

end GoldbergRevisited
