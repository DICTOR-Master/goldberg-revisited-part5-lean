module

public import GoldbergFurther.P5KBv

@[expose] public section

/-!
# The further nine-faced space-filler 252-38, a Dirichlet region of the group Pn-3m, fills space (part 23)

Part 23 of the separation check of `p5kbCert` (module `P5KB`): copies 23 to 23; the certificate checks, and the theorem.
-/

namespace GoldbergRevisited

open Set

section P5KBw


theorem p5kbCert_c23_8 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c23_9 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c23_10 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c23_11 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c23_12 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c23_13 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c23_14 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c23_15 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c23_16 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c23_17 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c23_18 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c23_19 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c23_20 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c23_21 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c23_22 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c23_23 : p5kbCert.sepCell ⟨23, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kbCert_row23 : p5kbCert.sepRow ⟨23, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kbCert_c23_0, p5kbCert_c23_1, p5kbCert_c23_2, p5kbCert_c23_3, p5kbCert_c23_4, p5kbCert_c23_5, p5kbCert_c23_6, p5kbCert_c23_7, p5kbCert_c23_8, p5kbCert_c23_9, p5kbCert_c23_10, p5kbCert_c23_11, p5kbCert_c23_12, p5kbCert_c23_13, p5kbCert_c23_14, p5kbCert_c23_15, p5kbCert_c23_16, p5kbCert_c23_17, p5kbCert_c23_18, p5kbCert_c23_19, p5kbCert_c23_20, p5kbCert_c23_21, p5kbCert_c23_22, p5kbCert_c23_23]

theorem p5kbCert_tet23 : p5kbCert.tetRow ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kb_rest_of {c : Cert} (h : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.volOK) = true)
    (ht : c.tetSepOK = true) : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.tetSepOK && c.volOK) = true := by
  simp only [Bool.and_eq_true] at h ⊢
  tauto

theorem p5kbCert_rest : (p5kbCert.orthoOK && p5kbCert.normalsOK && p5kbCert.detOK && p5kbCert.tetsIdxOK &&
    p5kbCert.tetSepOK && p5kbCert.volOK) = true :=
  p5kb_rest_of p5kbCert_rest0 (Cert.tetSepOK_of fun ⟨i, hi⟩ => by
    have hi' : i < 24 := hi
    interval_cases i
    exacts [p5kbCert_tet0, p5kbCert_tet1, p5kbCert_tet2, p5kbCert_tet3, p5kbCert_tet4, p5kbCert_tet5, p5kbCert_tet6, p5kbCert_tet7, p5kbCert_tet8, p5kbCert_tet9, p5kbCert_tet10, p5kbCert_tet11, p5kbCert_tet12, p5kbCert_tet13, p5kbCert_tet14, p5kbCert_tet15, p5kbCert_tet16, p5kbCert_tet17, p5kbCert_tet18, p5kbCert_tet19, p5kbCert_tet20, p5kbCert_tet21, p5kbCert_tet22, p5kbCert_tet23])

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5kbCert_check : p5kbCert.check = true :=
  Cert.check_of_parts p5kbCert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5kbCert_reach0, p5kbCert_reach1, p5kbCert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 24 := hi
      interval_cases i
      exacts [p5kbCert_row0, p5kbCert_row1, p5kbCert_row2, p5kbCert_row3, p5kbCert_row4, p5kbCert_row5, p5kbCert_row6, p5kbCert_row7, p5kbCert_row8, p5kbCert_row9, p5kbCert_row10, p5kbCert_row11, p5kbCert_row12, p5kbCert_row13, p5kbCert_row14, p5kbCert_row15, p5kbCert_row16, p5kbCert_row17, p5kbCert_row18, p5kbCert_row19, p5kbCert_row20, p5kbCert_row21, p5kbCert_row22, p5kbCert_row23])

/-- **the further nine-faced space-filler 252-38**: the Dirichlet region of the point `(1/12, 1/3, 1/3)` in its orbit under Pn-3m (252-38, 18 edges) -/
def ennea252_38 : Set Space := convexHull ℝ {!₂[(-1/4), (1/4), (1/4)], !₂[(-1/5), (2/5), (2/5)], !₂[(-1/10), (1/10), (3/10)], !₂[(-1/10), (3/10), (1/10)], !₂[0, 0, 0], !₂[0, (1/4), (1/2)], !₂[0, (1/2), (1/4)], !₂[0, (1/2), (1/2)], !₂[(1/5), (2/5), (3/5)], !₂[(1/5), (3/5), (2/5)], !₂[(1/2), (1/2), (1/2)]}

theorem p5kbCert_piece : p5kbCert.piece = ennea252_38 := by
  rw [Cert.piece, hullL, ennea252_38]
  congr 1
  simp only [p5kbCert, p5kbCorners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **the region 252-38 fills space** -/
theorem ennea252_38_fillsSpace : FillsSpace ennea252_38 := p5kbCert_piece ▸ Cert.fillsSpace p5kbCert_check

end P5KBw

end GoldbergRevisited
