module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5Stretch
public import GoldbergRevisited.P5Trap12z  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 9-XVII (two 8-XXVII fused at their bases) fills space

M. Goldberg, "On the space-filling enneahedra", Geom. Dedicata 12 (1982), Section 3: "Two space-fillers 8-XXVII of the same height or of different
heights can be fused at their bases to produce 9-XVII", and the same for 8-XXVII-0 (table: 9-XVII, 19 edges, 1242-2(10), join of two
8-XXVII; 9-XVIII, 17 edges, 315-46, join of two 8-XXVII-0).

**The piece** (one member, pinwheel fraction `f = 1/4`, equal heights): 8-XXVII, that is Part III's triangular pinwheel piece 7-XXIX cut by
the regular hexagonal prism of inradius 1/2, joined with its
mirror image in its base (frame height `z = -1`): 1242-2(10), 19 edges (exact, `join17.py` and `gen_p5_tri.py` of the Part V study).

* the tiling: layers of hexagonal prisms, each layer the mirror image of the next in their common plane; the six motions about
  the axis carry the join onto the joins of all six parts of the central prism, with the lattice `T (1,0,0)`, `T (0,1,0)`,
  `T (0,0,4)`; certificate `p5t17Cert`.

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

section P5Tri17

/-- the corners of 9-XVII (one member) -/
def p5t17Corners : List Q3 := [![-12/5, -17/5, -13/5], ![-7/3, -10/3, -7/3], ![-2, -2, -2], ![-5/3, -5/3, -2/3], ![-8/5, -7/5, -3/5], ![-6/5, -1, -1/5], ![-1, -1, 0], ![-3/5, -8/5, -7/5], ![-1/5, -6/5, -1], ![0, 0, 0], ![1, 0, 1], ![6/5, 1/5, 1]]

/-- the six motions: the turns by 120 degrees about `(1,1,1)` and the half-turns about the three 2-fold axes perpendicular to it -/
def p5t17Mots : Fin 6 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![0, 0, 0]⟩]

def p5t17Cert : Cert where
  corners := p5t17Corners
  m := 6
  mot := p5t17Mots
  basis := ![![1, -1, 0], ![1, 0, -1], ![4, 4, 4]]
  reach := 1
  normals := [![1, -1, 0], ![0, 1, -1], ![1, 0, -1], ![5, -1, -1], ![3, -8, 1], ![4, 1, -5], ![4, -5, 1], ![5, -1, -4], ![1, -5, 4], ![1, 4, -5], ![2, 1, -2], ![1, -2, 2], ![5, -4, -1], ![6, -7, 4], ![7, -4, -6], ![4, 6, -7], ![2, -2, -1], ![23, 17, -55], ![55, -23, -17], ![17, -55, 23], ![6, -1, -5], ![19, -1, -17], ![5, -6, 1], ![17, -19, 1], ![1, 5, -6], ![1, 17, -19], ![1, 1, -3], ![1, -1, -1], ![5, 5, -7], ![1, -5, 1], ![3, -1, -1], ![7, -5, -5], ![1, -1, 1], ![1, 1, -5], ![1, -3, 1], ![5, -7, 5], ![1, 1, -1], ![7, -3, -1], ![1, -19, 17], ![1, -7, 3], ![17, 1, -19], ![3, 1, -7], ![19, -17, -1], ![1, -6, 5], ![8, -1, -3], ![8, -11, 7], ![7, -47, 55], ![2, 16, -17], ![5, 1, -6], ![7, 8, -11], ![55, 7, -47], ![17, -2, -16], ![6, -5, -1], ![1, 3, -8], ![11, -7, -8], ![47, -55, -7], ![16, -17, 2], ![3, -7, 1], ![7, -6, -4], ![1, 2, -2], ![1, -8, 3], ![11, -8, -7], ![17, 23, -55], ![47, -7, -55], ![16, 2, -17], ![1, 3, -7], ![4, -7, 6], ![2, -1, -2], ![3, 1, -8], ![7, -11, 8], ![55, -17, -23], ![55, -47, 7], ![17, -16, -2], ![7, -1, -3], ![6, 4, -7], ![2, -2, 1], ![8, -3, -1], ![8, 7, -11], ![23, -55, 17], ![7, 55, -47], ![2, -17, 16]]
  tets := [(0, 1, 3, 6), (0, 1, 6, 10), (0, 2, 4, 5), (0, 2, 5, 9), (0, 2, 7, 8), (0, 2, 8, 9), (0, 3, 4, 5), (0, 3, 5, 6), (0, 5, 6, 10), (0, 5, 10, 11), (0, 5, 11, 9), (0, 8, 9, 11)]

theorem p5t17Cert_rest : (p5t17Cert.orthoOK && p5t17Cert.normalsOK && p5t17Cert.detOK && p5t17Cert.tetsIdxOK &&
    p5t17Cert.tetSepOK && p5t17Cert.volOK) = true := by decide +kernel

theorem p5t17Cert_reach0 : (p5t17Cert.allCorners.all fun u => p5t17Cert.allCorners.all fun w =>
    decide (dotQ (p5t17Cert.dual 0) u - dotQ (p5t17Cert.dual 0) w < ((p5t17Cert.reach : ℚ) + 1) * p5t17Cert.delta)) = true := by
  decide +kernel

theorem p5t17Cert_reach1 : (p5t17Cert.allCorners.all fun u => p5t17Cert.allCorners.all fun w =>
    decide (dotQ (p5t17Cert.dual 1) u - dotQ (p5t17Cert.dual 1) w < ((p5t17Cert.reach : ℚ) + 1) * p5t17Cert.delta)) = true := by
  decide +kernel

theorem p5t17Cert_reach2 : (p5t17Cert.allCorners.all fun u => p5t17Cert.allCorners.all fun w =>
    decide (dotQ (p5t17Cert.dual 2) u - dotQ (p5t17Cert.dual 2) w < ((p5t17Cert.reach : ℚ) + 1) * p5t17Cert.delta)) = true := by
  decide +kernel

theorem p5t17Cert_row0 : p5t17Cert.sepRow ⟨0, by decide⟩ = true := by decide +kernel

theorem p5t17Cert_row1 : p5t17Cert.sepRow ⟨1, by decide⟩ = true := by decide +kernel

theorem p5t17Cert_row2 : p5t17Cert.sepRow ⟨2, by decide⟩ = true := by decide +kernel

theorem p5t17Cert_row3 : p5t17Cert.sepRow ⟨3, by decide⟩ = true := by decide +kernel

theorem p5t17Cert_row4 : p5t17Cert.sepRow ⟨4, by decide⟩ = true := by decide +kernel

theorem p5t17Cert_row5 : p5t17Cert.sepRow ⟨5, by decide⟩ = true := by decide +kernel

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5t17Cert_check : p5t17Cert.check = true :=
  Cert.check_of_parts p5t17Cert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5t17Cert_reach0, p5t17Cert_reach1, p5t17Cert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 6 := hi
      interval_cases i
      exacts [p5t17Cert_row0, p5t17Cert_row1, p5t17Cert_row2, p5t17Cert_row3, p5t17Cert_row4, p5t17Cert_row5])


/-- **Goldberg's 9-XVII** (one member: 8-XXVII with `f = 1/4`, height `√6/2`, joined with its mirror image in its base; scaled by `√2`, axis
along `(1,1,1)`; 1242-2(10)) -/
def goldberg9XVII : Set Space := convexHull ℝ {!₂[(-12/5), (-17/5), (-13/5)], !₂[(-7/3), (-10/3), (-7/3)], !₂[(-2), (-2), (-2)], !₂[(-5/3), (-5/3), (-2/3)], !₂[(-8/5), (-7/5), (-3/5)], !₂[(-6/5), (-1), (-1/5)], !₂[(-1), (-1), 0], !₂[(-3/5), (-8/5), (-7/5)], !₂[(-1/5), (-6/5), (-1)], !₂[0, 0, 0], !₂[1, 0, 1], !₂[(6/5), (1/5), 1]}

theorem p5t17Cert_piece : p5t17Cert.piece = goldberg9XVII := by
  rw [Cert.piece, hullL, goldberg9XVII]
  congr 1
  simp only [p5t17Cert, p5t17Corners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **9-XVII fills space** -/
theorem goldberg9XVII_fillsSpace : FillsSpace goldberg9XVII := p5t17Cert_piece ▸ Cert.fillsSpace p5t17Cert_check


/-- the stretch along `(1,1,1)` commutes with the six motions -/
theorem p5t17_commute (a : ℝ) (ha : a ≠ 0) (k : Fin 6) (z : Space) :
    (p5t17Mots k).linR (stretchL a ha z) = stretchL a ha ((p5t17Mots k).linR z) := by
  rw [stretchL_apply, stretchL_apply]
  ext i; fin_cases k <;> fin_cases i <;> simp [Mot.linR_apply, p5t17Mots, Octahedra.stretch111] <;> first | ring1 | (left; ring1)

/-- **9-XVII of every height fills space**: the image of the member under the stretch by `a > 0` along the axis of the prism -/
theorem goldberg9XVII_stretch_fillsSpace {a : ℝ} (ha : 0 < a) : FillsSpace (Octahedra.stretch111 a '' goldberg9XVII) := by
  rw [stretchL_coe a ha.ne', ← p5t17Cert_piece]
  exact Cert.fillsSpace_image p5t17Cert p5t17Cert_check _ (p5t17_commute a ha.ne')


end P5Tri17

end GoldbergRevisited
