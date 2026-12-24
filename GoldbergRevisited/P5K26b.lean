module

public import GoldbergRevisited.P5K26

@[expose] public section

/-!
# Goldberg's 9-XXVI (Koch 9/10-2), a Dirichlet region of the group I-43m, fills space (part 2)

Rows 6 to 11 of the separation check of `p5k26Cert` (module `P5K26`); the certificate checks, and the theorem.
-/

namespace GoldbergRevisited

open Set

section P5K26b


theorem p5k26Cert_row6 : p5k26Cert.sepRow ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k26Cert_row7 : p5k26Cert.sepRow ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k26Cert_row8 : p5k26Cert.sepRow ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k26Cert_row9 : p5k26Cert.sepRow ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k26Cert_row10 : p5k26Cert.sepRow ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k26Cert_row11 : p5k26Cert.sepRow ⟨11, by decide⟩ = true := by decide +kernel

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5k26Cert_check : p5k26Cert.check = true :=
  Cert.check_of_parts p5k26Cert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5k26Cert_reach0, p5k26Cert_reach1, p5k26Cert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 12 := hi
      interval_cases i
      exacts [p5k26Cert_row0, p5k26Cert_row1, p5k26Cert_row2, p5k26Cert_row3, p5k26Cert_row4, p5k26Cert_row5, p5k26Cert_row6, p5k26Cert_row7, p5k26Cert_row8, p5k26Cert_row9, p5k26Cert_row10, p5k26Cert_row11])

/-- **Goldberg's 9-XXVI (Koch 9/10-2)**: the Dirichlet region of the point `(1/12, 1/3, 1/3)` in its orbit under I-43m (72-127, 17 edges) -/
def goldberg9XXVI : Set Space := convexHull ℝ {!₂[(-1/7), (3/7), (3/7)], !₂[0, 0, 0], !₂[0, (1/4), (1/2)], !₂[0, (1/2), (1/4)], !₂[0, (1/2), (1/2)], !₂[(1/14), (1/14), (5/14)], !₂[(1/14), (5/14), (1/14)], !₂[(1/7), (3/7), (4/7)], !₂[(1/7), (4/7), (3/7)], !₂[(1/2), (1/2), (1/2)]}

theorem p5k26Cert_piece : p5k26Cert.piece = goldberg9XXVI := by
  rw [Cert.piece, hullL, goldberg9XXVI]
  congr 1
  simp only [p5k26Cert, p5k26Corners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **9-XXVI fills space** -/
theorem goldberg9XXVI_fillsSpace : FillsSpace goldberg9XXVI := p5k26Cert_piece ▸ Cert.fillsSpace p5k26Cert_check

end P5K26b

end GoldbergRevisited
