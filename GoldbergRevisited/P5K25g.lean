module

public import GoldbergRevisited.P5K25f

@[expose] public section

/-!
# Goldberg's 9-XXV (Koch 9/8-2), a Dirichlet region of the group Fm-3c, fills space (part 7)

Part 7 of the separation check of `p5k25Cert` (module `P5K25`): copies 23 to 23; the certificate checks, and the theorem.
-/

namespace GoldbergRevisited

open Set

section P5K25g


theorem p5k25Cert_tet23 : p5k25Cert.tetRow ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25_rest_of {c : Cert} (h : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.volOK) = true)
    (ht : c.tetSepOK = true) : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.tetSepOK && c.volOK) = true := by
  simp only [Bool.and_eq_true] at h ⊢
  tauto

theorem p5k25Cert_rest : (p5k25Cert.orthoOK && p5k25Cert.normalsOK && p5k25Cert.detOK && p5k25Cert.tetsIdxOK &&
    p5k25Cert.tetSepOK && p5k25Cert.volOK) = true :=
  p5k25_rest_of p5k25Cert_rest0 (Cert.tetSepOK_of fun ⟨i, hi⟩ => by
    have hi' : i < 24 := hi
    interval_cases i
    exacts [p5k25Cert_tet0, p5k25Cert_tet1, p5k25Cert_tet2, p5k25Cert_tet3, p5k25Cert_tet4, p5k25Cert_tet5, p5k25Cert_tet6, p5k25Cert_tet7, p5k25Cert_tet8, p5k25Cert_tet9, p5k25Cert_tet10, p5k25Cert_tet11, p5k25Cert_tet12, p5k25Cert_tet13, p5k25Cert_tet14, p5k25Cert_tet15, p5k25Cert_tet16, p5k25Cert_tet17, p5k25Cert_tet18, p5k25Cert_tet19, p5k25Cert_tet20, p5k25Cert_tet21, p5k25Cert_tet22, p5k25Cert_tet23])

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5k25Cert_check : p5k25Cert.check = true :=
  Cert.check_of_parts p5k25Cert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5k25Cert_reach0, p5k25Cert_reach1, p5k25Cert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 24 := hi
      interval_cases i
      exacts [p5k25Cert_row0, p5k25Cert_row1, p5k25Cert_row2, p5k25Cert_row3, p5k25Cert_row4, p5k25Cert_row5, p5k25Cert_row6, p5k25Cert_row7, p5k25Cert_row8, p5k25Cert_row9, p5k25Cert_row10, p5k25Cert_row11, p5k25Cert_row12, p5k25Cert_row13, p5k25Cert_row14, p5k25Cert_row15, p5k25Cert_row16, p5k25Cert_row17, p5k25Cert_row18, p5k25Cert_row19, p5k25Cert_row20, p5k25Cert_row21, p5k25Cert_row22, p5k25Cert_row23])

/-- **Goldberg's 9-XXV (Koch 9/8-2)**: the Dirichlet region of the point `(1/12, 1/6, 1/4)` in its orbit under Fm-3c (36-305, 15 edges) -/
def goldberg9XXV : Set Space := convexHull ℝ {!₂[(-1/20), (3/20), (1/4)], !₂[0, 0, 0], !₂[0, 0, (1/2)], !₂[0, (1/4), (1/4)], !₂[(1/20), (1/4), (3/20)], !₂[(1/20), (1/4), (7/20)], !₂[(3/20), (1/20), (1/4)], !₂[(1/4), (1/4), (1/4)]}

theorem p5k25Cert_piece : p5k25Cert.piece = goldberg9XXV := by
  rw [Cert.piece, hullL, goldberg9XXV]
  congr 1
  simp only [p5k25Cert, p5k25Corners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **9-XXV fills space** -/
theorem goldberg9XXV_fillsSpace : FillsSpace goldberg9XXV := p5k25Cert_piece ▸ Cert.fillsSpace p5k25Cert_check

end P5K25g

end GoldbergRevisited
