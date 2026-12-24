module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5Stretch
public import GoldbergRevisited.P5Tri17  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 9-XVIII (two 8-XXVII-0 fused at their bases) fills space

M. Goldberg, "On the space-filling enneahedra", Geom. Dedicata 12 (1982), Section 3: "Two space-fillers 8-XXVII of the same height or of different
heights can be fused at their bases to produce 9-XVII", and the same for 8-XXVII-0 (table: 9-XVII, 19 edges, 1242-2(10), join of two
8-XXVII; 9-XVIII, 17 edges, 315-46, join of two 8-XXVII-0).

**The piece** (one member, pinwheel fraction `f = 1/4`, equal heights): 8-XXVII-0, that is Part III's triangular pinwheel piece 7-XXIX cut by
the regular hexagonal prism of inradius 1/2 with the bottom prism removed (frame heights `-4/5 ≤ z ≤ 4/5`), joined with its
mirror image in its base (frame height `z = -4/5`): 315-46, 17 edges (exact, `join17.py` and `gen_p5_tri.py` of the Part V study).

* the tiling: layers of hexagonal prisms, each layer the mirror image of the next in their common plane; the six motions about
  the axis carry the join onto the joins of all six parts of the central prism, with the lattice `T (1,0,0)`, `T (0,1,0)`,
  `T (0,0,16/5)`; certificate `p5t18Cert`.

**The frame.** The pieces of the equilateral triangular prism have `√3` in their corners. In the triangular frame `(u, v, z)`
(`x = u + v/2`, `y = √3/2 · v`) the corners are rational, and the linear map `T (u, v, z) = u (1,-1,0) + v (1,0,-1) + z (1,1,1)`
carries the frame into space so that `T` is a similarity on the member of height `H = √6/2` (circumradius 1): `(1,-1,0)` and
`(1,0,-1)` are 60 degrees apart and of length `√2`, and `(1,1,1)` is perpendicular to both, of length `√3 = √2 · √6/2`. So the piece
below is that member, scaled by `√2` and placed with the axis of the prism along `(1,1,1)`; there the turns by 120 degrees about the
axis, the half-turns about the horizontal 2-fold axes and the mirrors are rational orthogonal matrices, and the certificate of
`Tiling.lean` applies (generated and checked exactly by `scripts/gen_p5_tri.py` of the Part V study; checked here by `decide +kernel`).
-/

namespace GoldbergRevisited

open Set

section P5Tri18

/-- the corners of 9-XVIII (one member) -/
def p5t18Corners : List Q3 := [![-2, -3, -11/5], ![-29/15, -44/15, -29/15], ![-8/5, -8/5, -8/5], ![-19/15, -19/15, -4/15], ![-6/5, -1, -1/5], ![-1, -1, 0], ![-1/5, -6/5, -1], ![0, 0, 0], ![1, 0, 1], ![6/5, 1/5, 1]]

/-- the six motions: the turns by 120 degrees about `(1,1,1)` and the half-turns about the three 2-fold axes perpendicular to it -/
def p5t18Mots : Fin 6 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![0, 0, 0]⟩]

def p5t18Cert : Cert where
  corners := p5t18Corners
  m := 6
  mot := p5t18Mots
  basis := ![![1, -1, 0], ![1, 0, -1], ![16/5, 16/5, 16/5]]
  reach := 1
  normals := [![1, -1, 0], ![0, 1, -1], ![1, 0, -1], ![5, -1, -1], ![7, -5, -5], ![5, 5, -7], ![5, -7, 5], ![1, -5, 1], ![1, 1, -5], ![4, -5, 1], ![1, 4, -5], ![5, -1, -4], ![5, -4, -1], ![4, 1, -5], ![1, -5, 4], ![1, -17, 15], ![15, 1, -17], ![17, -15, -1], ![17, -1, -15], ![15, -17, 1], ![1, 15, -17], ![1, 1, -3], ![1, -1, -1], ![3, -1, -1], ![1, -1, 1], ![1, -3, 1], ![1, 1, -1], ![29, -9, -5], ![5, -29, 9], ![9, 5, -29], ![9, -29, 5], ![5, 9, -29], ![29, -5, -9], ![1, -6, 5], ![5, 3, -5], ![3, -13, 15], ![5, 43, -45], ![5, 1, -6], ![5, -5, -3], ![15, 3, -13], ![45, -5, -43], ![6, -5, -1], ![3, -5, 5], ![13, -15, -3], ![43, -45, 5], ![6, -1, -5], ![3, 5, -5], ![13, -3, -15], ![43, 5, -45], ![5, -6, 1], ![5, -3, -5], ![15, -13, 3], ![45, -43, -5], ![1, 5, -6], ![5, -5, 3], ![3, 15, -13], ![5, -45, 43]]
  tets := [(0, 1, 3, 5), (0, 1, 5, 8), (0, 2, 4, 7), (0, 2, 6, 7), (0, 3, 4, 5), (0, 4, 5, 8), (0, 4, 8, 9), (0, 4, 9, 7), (0, 6, 7, 9)]

theorem p5t18Cert_rest : (p5t18Cert.orthoOK && p5t18Cert.normalsOK && p5t18Cert.detOK && p5t18Cert.tetsIdxOK &&
    p5t18Cert.tetSepOK && p5t18Cert.volOK) = true := by decide +kernel

theorem p5t18Cert_reach0 : (p5t18Cert.allCorners.all fun u => p5t18Cert.allCorners.all fun w =>
    decide (dotQ (p5t18Cert.dual 0) u - dotQ (p5t18Cert.dual 0) w < ((p5t18Cert.reach : ℚ) + 1) * p5t18Cert.delta)) = true := by
  decide +kernel

theorem p5t18Cert_reach1 : (p5t18Cert.allCorners.all fun u => p5t18Cert.allCorners.all fun w =>
    decide (dotQ (p5t18Cert.dual 1) u - dotQ (p5t18Cert.dual 1) w < ((p5t18Cert.reach : ℚ) + 1) * p5t18Cert.delta)) = true := by
  decide +kernel

theorem p5t18Cert_reach2 : (p5t18Cert.allCorners.all fun u => p5t18Cert.allCorners.all fun w =>
    decide (dotQ (p5t18Cert.dual 2) u - dotQ (p5t18Cert.dual 2) w < ((p5t18Cert.reach : ℚ) + 1) * p5t18Cert.delta)) = true := by
  decide +kernel

theorem p5t18Cert_row0 : p5t18Cert.sepRow ⟨0, by decide⟩ = true := by decide +kernel

theorem p5t18Cert_row1 : p5t18Cert.sepRow ⟨1, by decide⟩ = true := by decide +kernel

theorem p5t18Cert_row2 : p5t18Cert.sepRow ⟨2, by decide⟩ = true := by decide +kernel

theorem p5t18Cert_row3 : p5t18Cert.sepRow ⟨3, by decide⟩ = true := by decide +kernel

theorem p5t18Cert_row4 : p5t18Cert.sepRow ⟨4, by decide⟩ = true := by decide +kernel

theorem p5t18Cert_row5 : p5t18Cert.sepRow ⟨5, by decide⟩ = true := by decide +kernel

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5t18Cert_check : p5t18Cert.check = true :=
  Cert.check_of_parts p5t18Cert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5t18Cert_reach0, p5t18Cert_reach1, p5t18Cert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 6 := hi
      interval_cases i
      exacts [p5t18Cert_row0, p5t18Cert_row1, p5t18Cert_row2, p5t18Cert_row3, p5t18Cert_row4, p5t18Cert_row5])


/-- **Goldberg's 9-XVIII** (one member: 8-XXVII-0 with `f = 1/4`, height `√6/2`, joined with its mirror image in its base; scaled by `√2`, axis
along `(1,1,1)`; 315-46) -/
def goldberg9XVIII : Set Space := convexHull ℝ {!₂[(-2), (-3), (-11/5)], !₂[(-29/15), (-44/15), (-29/15)], !₂[(-8/5), (-8/5), (-8/5)], !₂[(-19/15), (-19/15), (-4/15)], !₂[(-6/5), (-1), (-1/5)], !₂[(-1), (-1), 0], !₂[(-1/5), (-6/5), (-1)], !₂[0, 0, 0], !₂[1, 0, 1], !₂[(6/5), (1/5), 1]}

theorem p5t18Cert_piece : p5t18Cert.piece = goldberg9XVIII := by
  rw [Cert.piece, hullL, goldberg9XVIII]
  congr 1
  simp only [p5t18Cert, p5t18Corners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **9-XVIII fills space** -/
theorem goldberg9XVIII_fillsSpace : FillsSpace goldberg9XVIII := p5t18Cert_piece ▸ Cert.fillsSpace p5t18Cert_check


/-- the stretch along `(1,1,1)` commutes with the six motions -/
theorem p5t18_commute (a : ℝ) (ha : a ≠ 0) (k : Fin 6) (z : Space) :
    (p5t18Mots k).linR (stretchL a ha z) = stretchL a ha ((p5t18Mots k).linR z) := by
  rw [stretchL_apply, stretchL_apply]
  ext i; fin_cases k <;> fin_cases i <;> simp [Mot.linR_apply, p5t18Mots, Octahedra.stretch111] <;> first | ring1 | (left; ring1)

/-- **9-XVIII of every height fills space**: the image of the member under the stretch by `a > 0` along the axis of the prism -/
theorem goldberg9XVIII_stretch_fillsSpace {a : ℝ} (ha : 0 < a) : FillsSpace (Octahedra.stretch111 a '' goldberg9XVIII) := by
  rw [stretchL_coe a ha.ne', ← p5t18Cert_piece]
  exact Cert.fillsSpace_image p5t18Cert p5t18Cert_check _ (p5t18_commute a ha.ne')


end P5Tri18

end GoldbergRevisited
