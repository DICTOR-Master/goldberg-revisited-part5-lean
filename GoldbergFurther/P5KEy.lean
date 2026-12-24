module

public import GoldbergFurther.P5KEx

@[expose] public section

/-!
# The further nine-faced space-filler 1026-135, a Dirichlet region of the group I4_132, fills space (part 25)

Part 25 of the separation check of `p5keCert` (module `P5KE`): copies 23 to 23; the certificate checks, and the theorem.
-/

namespace GoldbergRevisited

open Set

section P5KEy


theorem p5keCert_c23_15 : p5keCert.sepCell ⟨23, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_16 : p5keCert.sepCell ⟨23, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_17 : p5keCert.sepCell ⟨23, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_18 : p5keCert.sepCell ⟨23, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_19 : p5keCert.sepCell ⟨23, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_20 : p5keCert.sepCell ⟨23, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_21 : p5keCert.sepCell ⟨23, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_22 : p5keCert.sepCell ⟨23, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5keCert_c23_23 : p5keCert.sepCell ⟨23, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5keCert_row23 : p5keCert.sepRow ⟨23, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5keCert_c23_0, p5keCert_c23_1, p5keCert_c23_2, p5keCert_c23_3, p5keCert_c23_4, p5keCert_c23_5, p5keCert_c23_6, p5keCert_c23_7, p5keCert_c23_8, p5keCert_c23_9, p5keCert_c23_10, p5keCert_c23_11, p5keCert_c23_12, p5keCert_c23_13, p5keCert_c23_14, p5keCert_c23_15, p5keCert_c23_16, p5keCert_c23_17, p5keCert_c23_18, p5keCert_c23_19, p5keCert_c23_20, p5keCert_c23_21, p5keCert_c23_22, p5keCert_c23_23]

theorem p5keCert_tet23 : p5keCert.tetRow ⟨23, by decide⟩ = true := by decide +kernel

theorem p5ke_rest_of {c : Cert} (h : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.volOK) = true)
    (ht : c.tetSepOK = true) : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.tetSepOK && c.volOK) = true := by
  simp only [Bool.and_eq_true] at h ⊢
  tauto

theorem p5keCert_rest : (p5keCert.orthoOK && p5keCert.normalsOK && p5keCert.detOK && p5keCert.tetsIdxOK &&
    p5keCert.tetSepOK && p5keCert.volOK) = true :=
  p5ke_rest_of p5keCert_rest0 (Cert.tetSepOK_of fun ⟨i, hi⟩ => by
    have hi' : i < 24 := hi
    interval_cases i
    exacts [p5keCert_tet0, p5keCert_tet1, p5keCert_tet2, p5keCert_tet3, p5keCert_tet4, p5keCert_tet5, p5keCert_tet6, p5keCert_tet7, p5keCert_tet8, p5keCert_tet9, p5keCert_tet10, p5keCert_tet11, p5keCert_tet12, p5keCert_tet13, p5keCert_tet14, p5keCert_tet15, p5keCert_tet16, p5keCert_tet17, p5keCert_tet18, p5keCert_tet19, p5keCert_tet20, p5keCert_tet21, p5keCert_tet22, p5keCert_tet23])

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5keCert_check : p5keCert.check = true :=
  Cert.check_of_parts p5keCert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5keCert_reach0, p5keCert_reach1, p5keCert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 24 := hi
      interval_cases i
      exacts [p5keCert_row0, p5keCert_row1, p5keCert_row2, p5keCert_row3, p5keCert_row4, p5keCert_row5, p5keCert_row6, p5keCert_row7, p5keCert_row8, p5keCert_row9, p5keCert_row10, p5keCert_row11, p5keCert_row12, p5keCert_row13, p5keCert_row14, p5keCert_row15, p5keCert_row16, p5keCert_row17, p5keCert_row18, p5keCert_row19, p5keCert_row20, p5keCert_row21, p5keCert_row22, p5keCert_row23])

/-- **the further nine-faced space-filler 1026-135**: the Dirichlet region of the point `(1/24, 5/24, 7/24)` in its orbit under I4_132 (1026-135, 16 edges) -/
def ennea1026_135 : Set Space := convexHull ℝ {!₂[(-1/8), (1/8), (3/8)], !₂[(-1/8), (1/8), (5/8)], !₂[(-1/24), (5/24), (1/8)], !₂[(1/24), (7/24), (1/8)], !₂[(1/8), (1/24), (7/24)], !₂[(1/8), (1/8), (1/8)], !₂[(1/8), (3/8), (3/8)], !₂[(1/8), (3/8), (5/8)], !₂[(3/8), (3/8), (3/8)]}

theorem p5keCert_piece : p5keCert.piece = ennea1026_135 := by
  rw [Cert.piece, hullL, ennea1026_135]
  congr 1
  simp only [p5keCert, p5keCorners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **the region 1026-135 fills space** -/
theorem ennea1026_135_fillsSpace : FillsSpace ennea1026_135 := p5keCert_piece ▸ Cert.fillsSpace p5keCert_check

end P5KEy

end GoldbergRevisited
