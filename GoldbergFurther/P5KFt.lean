module

public import GoldbergFurther.P5KFs

@[expose] public section

/-!
# The further nine-faced space-filler 216-135, a Dirichlet region of the group I4_132, fills space (part 20)

Part 20 of the separation check of `p5kfCert` (module `P5KF`): copies 23 to 23; the certificate checks, and the theorem.
-/

namespace GoldbergRevisited

open Set

section P5KFt


theorem p5kfCert_c23_20 : p5kfCert.sepCell ⟨23, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c23_21 : p5kfCert.sepCell ⟨23, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c23_22 : p5kfCert.sepCell ⟨23, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c23_23 : p5kfCert.sepCell ⟨23, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kfCert_row23 : p5kfCert.sepRow ⟨23, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kfCert_c23_0, p5kfCert_c23_1, p5kfCert_c23_2, p5kfCert_c23_3, p5kfCert_c23_4, p5kfCert_c23_5, p5kfCert_c23_6, p5kfCert_c23_7, p5kfCert_c23_8, p5kfCert_c23_9, p5kfCert_c23_10, p5kfCert_c23_11, p5kfCert_c23_12, p5kfCert_c23_13, p5kfCert_c23_14, p5kfCert_c23_15, p5kfCert_c23_16, p5kfCert_c23_17, p5kfCert_c23_18, p5kfCert_c23_19, p5kfCert_c23_20, p5kfCert_c23_21, p5kfCert_c23_22, p5kfCert_c23_23]

theorem p5kfCert_tet23 : p5kfCert.tetRow ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kf_rest_of {c : Cert} (h : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.volOK) = true)
    (ht : c.tetSepOK = true) : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.tetSepOK && c.volOK) = true := by
  simp only [Bool.and_eq_true] at h ⊢
  tauto

theorem p5kfCert_rest : (p5kfCert.orthoOK && p5kfCert.normalsOK && p5kfCert.detOK && p5kfCert.tetsIdxOK &&
    p5kfCert.tetSepOK && p5kfCert.volOK) = true :=
  p5kf_rest_of p5kfCert_rest0 (Cert.tetSepOK_of fun ⟨i, hi⟩ => by
    have hi' : i < 24 := hi
    interval_cases i
    exacts [p5kfCert_tet0, p5kfCert_tet1, p5kfCert_tet2, p5kfCert_tet3, p5kfCert_tet4, p5kfCert_tet5, p5kfCert_tet6, p5kfCert_tet7, p5kfCert_tet8, p5kfCert_tet9, p5kfCert_tet10, p5kfCert_tet11, p5kfCert_tet12, p5kfCert_tet13, p5kfCert_tet14, p5kfCert_tet15, p5kfCert_tet16, p5kfCert_tet17, p5kfCert_tet18, p5kfCert_tet19, p5kfCert_tet20, p5kfCert_tet21, p5kfCert_tet22, p5kfCert_tet23])

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5kfCert_check : p5kfCert.check = true :=
  Cert.check_of_parts p5kfCert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5kfCert_reach0, p5kfCert_reach1, p5kfCert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 24 := hi
      interval_cases i
      exacts [p5kfCert_row0, p5kfCert_row1, p5kfCert_row2, p5kfCert_row3, p5kfCert_row4, p5kfCert_row5, p5kfCert_row6, p5kfCert_row7, p5kfCert_row8, p5kfCert_row9, p5kfCert_row10, p5kfCert_row11, p5kfCert_row12, p5kfCert_row13, p5kfCert_row14, p5kfCert_row15, p5kfCert_row16, p5kfCert_row17, p5kfCert_row18, p5kfCert_row19, p5kfCert_row20, p5kfCert_row21, p5kfCert_row22, p5kfCert_row23])

/-- **the further nine-faced space-filler 216-135**: the Dirichlet region of the point `(1/12, 1/3, 1/3)` in its orbit under I4_132 (216-135, 16 edges) -/
def ennea216_135 : Set Space := convexHull ℝ {!₂[(-1/8), (3/8), (1/8)], !₂[(-1/8), (3/8), (3/8)], !₂[0, (1/4), (13/24)], !₂[(1/8), (1/8), (1/8)], !₂[(1/8), (1/8), (3/8)], !₂[(1/8), (3/8), (1/8)], !₂[(1/8), (3/8), (5/8)], !₂[(1/4), (7/24), (1/2)], !₂[(3/8), (3/8), (3/8)]}

theorem p5kfCert_piece : p5kfCert.piece = ennea216_135 := by
  rw [Cert.piece, hullL, ennea216_135]
  congr 1
  simp only [p5kfCert, p5kfCorners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **the region 216-135 fills space** -/
theorem ennea216_135_fillsSpace : FillsSpace ennea216_135 := p5kfCert_piece ▸ Cert.fillsSpace p5kfCert_check

end P5KFt

end GoldbergRevisited
