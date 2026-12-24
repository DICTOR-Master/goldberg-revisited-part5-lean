module

public import GoldbergFurther.P5KDh

@[expose] public section

/-!
# The further nine-faced space-filler 36-143, a Dirichlet region of the group I-43d, fills space (part 9)

Part 9 of the separation check of `p5kdCert` (module `P5KD`): copies 23 to 23; the certificate checks, and the theorem.
-/

namespace GoldbergRevisited

open Set

section P5KDi


theorem p5kdCert_c23_17 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_18 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_19 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_20 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_21 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_22 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c23_23 : p5kdCert.sepCell ⟨23, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row23 : p5kdCert.sepRow ⟨23, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c23_0, p5kdCert_c23_1, p5kdCert_c23_2, p5kdCert_c23_3, p5kdCert_c23_4, p5kdCert_c23_5, p5kdCert_c23_6, p5kdCert_c23_7, p5kdCert_c23_8, p5kdCert_c23_9, p5kdCert_c23_10, p5kdCert_c23_11, p5kdCert_c23_12, p5kdCert_c23_13, p5kdCert_c23_14, p5kdCert_c23_15, p5kdCert_c23_16, p5kdCert_c23_17, p5kdCert_c23_18, p5kdCert_c23_19, p5kdCert_c23_20, p5kdCert_c23_21, p5kdCert_c23_22, p5kdCert_c23_23]

theorem p5kdCert_tet23 : p5kdCert.tetRow ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kd_rest_of {c : Cert} (h : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.volOK) = true)
    (ht : c.tetSepOK = true) : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.tetSepOK && c.volOK) = true := by
  simp only [Bool.and_eq_true] at h ⊢
  tauto

theorem p5kdCert_rest : (p5kdCert.orthoOK && p5kdCert.normalsOK && p5kdCert.detOK && p5kdCert.tetsIdxOK &&
    p5kdCert.tetSepOK && p5kdCert.volOK) = true :=
  p5kd_rest_of p5kdCert_rest0 (Cert.tetSepOK_of fun ⟨i, hi⟩ => by
    have hi' : i < 24 := hi
    interval_cases i
    exacts [p5kdCert_tet0, p5kdCert_tet1, p5kdCert_tet2, p5kdCert_tet3, p5kdCert_tet4, p5kdCert_tet5, p5kdCert_tet6, p5kdCert_tet7, p5kdCert_tet8, p5kdCert_tet9, p5kdCert_tet10, p5kdCert_tet11, p5kdCert_tet12, p5kdCert_tet13, p5kdCert_tet14, p5kdCert_tet15, p5kdCert_tet16, p5kdCert_tet17, p5kdCert_tet18, p5kdCert_tet19, p5kdCert_tet20, p5kdCert_tet21, p5kdCert_tet22, p5kdCert_tet23])

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5kdCert_check : p5kdCert.check = true :=
  Cert.check_of_parts p5kdCert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5kdCert_reach0, p5kdCert_reach1, p5kdCert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 24 := hi
      interval_cases i
      exacts [p5kdCert_row0, p5kdCert_row1, p5kdCert_row2, p5kdCert_row3, p5kdCert_row4, p5kdCert_row5, p5kdCert_row6, p5kdCert_row7, p5kdCert_row8, p5kdCert_row9, p5kdCert_row10, p5kdCert_row11, p5kdCert_row12, p5kdCert_row13, p5kdCert_row14, p5kdCert_row15, p5kdCert_row16, p5kdCert_row17, p5kdCert_row18, p5kdCert_row19, p5kdCert_row20, p5kdCert_row21, p5kdCert_row22, p5kdCert_row23])

/-- **the further nine-faced space-filler 36-143**: the Dirichlet region of the point `(0, 0, 1/8)` in its orbit under I-43d (36-143, 15 edges) -/
def ennea36_143 : Set Space := convexHull ℝ {!₂[(-1/4), 0, 0], !₂[(-1/8), 0, (1/4)], !₂[(-1/12), (-1/12), (-1/12)], !₂[0, (-1/4), 0], !₂[0, (-1/4), (1/4)], !₂[0, (1/4), (1/4)], !₂[(1/6), (1/6), (1/6)], !₂[(1/4), 0, (1/4)]}

theorem p5kdCert_piece : p5kdCert.piece = ennea36_143 := by
  rw [Cert.piece, hullL, ennea36_143]
  congr 1
  simp only [p5kdCert, p5kdCorners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **the region 36-143 fills space** -/
theorem ennea36_143_fillsSpace : FillsSpace ennea36_143 := p5kdCert_piece ▸ Cert.fillsSpace p5kdCert_check

end P5KDi

end GoldbergRevisited
