module

public import GoldbergRevisited.P5K27i

@[expose] public section

/-!
# Goldberg's 9-XXVII (Koch 9/12-2), a Dirichlet region of the group I-43m, fills space (part 10)

Part 10 of the separation check of `p5k27Cert` (module `P5K27`): copies 11 to 11; the certificate checks, and the theorem.
-/

namespace GoldbergRevisited

open Set

section P5K27j


theorem p5k27Cert_c11_11 : p5k27Cert.sepCell ⟨11, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_row11 : p5k27Cert.sepRow ⟨11, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5k27Cert_c11_0, p5k27Cert_c11_1, p5k27Cert_c11_2, p5k27Cert_c11_3, p5k27Cert_c11_4, p5k27Cert_c11_5, p5k27Cert_c11_6, p5k27Cert_c11_7, p5k27Cert_c11_8, p5k27Cert_c11_9, p5k27Cert_c11_10, p5k27Cert_c11_11]

theorem p5k27Cert_tet11 : p5k27Cert.tetRow ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k27_rest_of {c : Cert} (h : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.volOK) = true)
    (ht : c.tetSepOK = true) : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.tetSepOK && c.volOK) = true := by
  simp only [Bool.and_eq_true] at h ⊢
  tauto

theorem p5k27Cert_rest : (p5k27Cert.orthoOK && p5k27Cert.normalsOK && p5k27Cert.detOK && p5k27Cert.tetsIdxOK &&
    p5k27Cert.tetSepOK && p5k27Cert.volOK) = true :=
  p5k27_rest_of p5k27Cert_rest0 (Cert.tetSepOK_of fun ⟨i, hi⟩ => by
    have hi' : i < 12 := hi
    interval_cases i
    exacts [p5k27Cert_tet0, p5k27Cert_tet1, p5k27Cert_tet2, p5k27Cert_tet3, p5k27Cert_tet4, p5k27Cert_tet5, p5k27Cert_tet6, p5k27Cert_tet7, p5k27Cert_tet8, p5k27Cert_tet9, p5k27Cert_tet10, p5k27Cert_tet11])

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5k27Cert_check : p5k27Cert.check = true :=
  Cert.check_of_parts p5k27Cert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5k27Cert_reach0, p5k27Cert_reach1, p5k27Cert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 12 := hi
      interval_cases i
      exacts [p5k27Cert_row0, p5k27Cert_row1, p5k27Cert_row2, p5k27Cert_row3, p5k27Cert_row4, p5k27Cert_row5, p5k27Cert_row6, p5k27Cert_row7, p5k27Cert_row8, p5k27Cert_row9, p5k27Cert_row10, p5k27Cert_row11])

/-- **Goldberg's 9-XXVII (Koch 9/12-2)**: the Dirichlet region of the point `(1/12, 1/12, 1/4)` in its orbit under I-43m (1080-2(10), 19 edges) -/
def goldberg9XXVII : Set Space := convexHull ℝ {!₂[(-1/5), (1/5), (1/5)], !₂[(-3/22), (3/22), (5/11)], !₂[0, 0, 0], !₂[0, 0, (1/2)], !₂[0, (1/4), (1/2)], !₂[(1/22), (4/11), (4/11)], !₂[(3/22), (-3/22), (5/11)], !₂[(3/22), (3/22), (6/11)], !₂[(1/5), (-1/5), (1/5)], !₂[(1/4), 0, (1/2)], !₂[(3/10), (3/10), (3/10)], !₂[(4/11), (1/22), (4/11)]}

theorem p5k27Cert_piece : p5k27Cert.piece = goldberg9XXVII := by
  rw [Cert.piece, hullL, goldberg9XXVII]
  congr 1
  simp only [p5k27Cert, p5k27Corners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **9-XXVII fills space** -/
theorem goldberg9XXVII_fillsSpace : FillsSpace goldberg9XXVII := p5k27Cert_piece ▸ Cert.fillsSpace p5k27Cert_check

end P5K27j

end GoldbergRevisited
