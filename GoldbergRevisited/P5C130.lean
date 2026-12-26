module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5TetRow
public import GoldbergRevisited.HeptaHalf
public import GoldbergRevisited.P5C13  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 13-I-0, rebuilt from interlocking layers, and its halves fill space

M. Goldberg, "Convex polyhedral space-fillers of more than twelve faces", Geom. Dedicata 8 (1979), Figs. 6 and 7 (13-I-0, 850-3(16));
"On the space-filling enneahedra", Geom. Dedicata 12 (1982): 13-I-0 is divided into two congruent parts in two ways.

**The piece** (rebuilt from Goldberg's top views, after DICTO's reading that each drawn layer holds one orientation of the
pentagons, so that the layers interlock): the Dirichlet region of the point `(1/8, 3/8, 0)` in the orbit of the
p4g points `(a, 1/2 - a)`, `(a - 1/2, a)`, `(-a, a - 1/2)`, `(1/2 - a, -a)` with `a = 1/8`, the second and fourth raised by one
layer of height `h`, `h^2 = 1/4`; given in the coordinates `(x, y, z/h)`, so that the corners are rational (the linear map
`(x, y, z) ↦ (x, y, z/h)` keeps the numbers of faces, edges and corners and the face sizes, the symbol 850-3(16)).
19 corners, 30 edges (exact; `check13b.py`, `halves13b.py`, `gen_p5_13.py` of the Part V study).

* the tiling: the four quarter turns about the `z` axis, the odd ones with a rise of one layer, and the lattice `(1,0,0)`,
  `(0,1,0)`, `(0,0,2)`; certificate `p5c130Cert`, checked by the kernel in parts.

DICTO, with Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set

section P5C130

/-- the corners of the cell -/
def p5c130Corners : List Q3 := [![-1/3, 1/6, 0], ![-3/10, 1/10, 0], ![0, 0, -1/2], ![0, 0, 1/2], ![0, 1/2, -1], ![0, 1/2, 1], ![1/10, 3/10, -1], ![1/10, 3/10, 1], ![1/6, 1/3, -1], ![1/6, 1/3, 1], ![1/5, 2/5, -1], ![1/5, 2/5, 1], ![3/10, -1/10, 0], ![1/3, 5/6, 0], ![2/5, 4/5, 0], ![1/2, 0, 0], ![1/2, 1/2, -1/2], ![1/2, 1/2, 1/2], ![3/5, 1/5, 0]]

/-- the quarter turns about the `z` axis, the odd ones with a rise of one layer -/
def p5c130Mots : Fin 4 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], ![0, 0, 1]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]], ![0, 0, 1]⟩]

noncomputable def p5c130Cert : Cert where
  corners := p5c130Corners
  m := 4
  mot := p5c130Mots
  basis := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 2]]
  reach := 1
  normals := [![0, 0, 1], ![6, -168, -25], ![168, 6, -25], ![6, -168, 25], ![168, 6, 25], ![9, 3, 5], ![9, 3, -5], ![1, -4, -1], ![1, -4, 1], ![3, -3, -2], ![3, -3, 2], ![22, 19, -1], ![1, 5, -1], ![5, -1, 1], ![4, 1, 1], ![19, -22, 17], ![19, -22, -17], ![4, 1, -1], ![9, -21, 1], ![9, -21, -1], ![12, 6, 1], ![12, 6, -1], ![22, 19, 17], ![22, 19, -17], ![1, 2, -1], ![1, 2, 1], ![8, 19, 1], ![19, -8, -1], ![34, 13, -1], ![34, 13, 1], ![2, -1, -1], ![2, -1, 1], ![8, 19, -1], ![6, -12, 1], ![3, 15, 4], ![6, -12, -1], ![1, 5, 1], ![3, 15, -4], ![3, 3, 2], ![12, -6, 5], ![13, -34, -1], ![19, -22, -1], ![3, 3, -2], ![12, -6, -5], ![13, -34, 1], ![19, -22, 1], ![1, -28, -17], ![1, -28, 17], ![19, -8, 1], ![3, -9, -5], ![15, -3, -4], ![3, -9, 5], ![5, -1, -1], ![15, -3, 4], ![6, 12, 5], ![6, 12, -5], ![22, 19, 1], ![21, 9, 1], ![28, 1, -17], ![21, 9, -1], ![28, 1, 17], ![2, 1, 1], ![2, 1, -1], ![1, -2, -1], ![1, -2, 1], ![1, -1, 0], ![1, 3, 0], ![3, 1, 0], ![1, 1, 0], ![1, -3, 0], ![3, -1, 0]]
  tets := [(0, 1, 2, 12), (0, 1, 12, 3), (0, 2, 6, 8), (0, 2, 8, 15), (0, 2, 15, 12), (0, 3, 7, 9), (0, 3, 9, 15), (0, 3, 15, 12), (0, 4, 6, 8), (0, 4, 8, 10), (0, 4, 10, 16), (0, 4, 16, 14), (0, 4, 14, 13), (0, 5, 7, 9), (0, 5, 9, 11), (0, 5, 11, 17), (0, 5, 17, 14), (0, 5, 14, 13), (0, 8, 10, 16), (0, 8, 16, 18), (0, 8, 18, 15), (0, 9, 11, 17), (0, 9, 17, 18), (0, 9, 18, 15), (0, 14, 16, 18), (0, 14, 18, 17)]

theorem p5c130Cert_rest0 : (p5c130Cert.orthoOK && p5c130Cert.normalsOK && p5c130Cert.detOK && p5c130Cert.tetsIdxOK &&
    p5c130Cert.volOK) = true := by decide +kernel

theorem p5c130Cert_reach0 : (p5c130Cert.allCorners.all fun u => p5c130Cert.allCorners.all fun w =>
    decide (dotQ (p5c130Cert.dual 0) u - dotQ (p5c130Cert.dual 0) w < ((p5c130Cert.reach : ℚ) + 1) * p5c130Cert.delta)) = true := by
  decide +kernel

theorem p5c130Cert_reach1 : (p5c130Cert.allCorners.all fun u => p5c130Cert.allCorners.all fun w =>
    decide (dotQ (p5c130Cert.dual 1) u - dotQ (p5c130Cert.dual 1) w < ((p5c130Cert.reach : ℚ) + 1) * p5c130Cert.delta)) = true := by
  decide +kernel

theorem p5c130Cert_reach2 : (p5c130Cert.allCorners.all fun u => p5c130Cert.allCorners.all fun w =>
    decide (dotQ (p5c130Cert.dual 2) u - dotQ (p5c130Cert.dual 2) w < ((p5c130Cert.reach : ℚ) + 1) * p5c130Cert.delta)) = true := by
  decide +kernel

theorem p5c130Cert_c0_0 : p5c130Cert.sepCell ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_c0_1 : p5c130Cert.sepCell ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_c0_2 : p5c130Cert.sepCell ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_c0_3 : p5c130Cert.sepCell ⟨0, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_row0 : p5c130Cert.sepRow ⟨0, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 4 := hj
  interval_cases j
  exacts [p5c130Cert_c0_0, p5c130Cert_c0_1, p5c130Cert_c0_2, p5c130Cert_c0_3]

theorem p5c130Cert_tet0 : p5c130Cert.tetRow ⟨0, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_c1_0 : p5c130Cert.sepCell ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_c1_1 : p5c130Cert.sepCell ⟨1, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_c1_2 : p5c130Cert.sepCell ⟨1, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_c1_3 : p5c130Cert.sepCell ⟨1, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_row1 : p5c130Cert.sepRow ⟨1, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 4 := hj
  interval_cases j
  exacts [p5c130Cert_c1_0, p5c130Cert_c1_1, p5c130Cert_c1_2, p5c130Cert_c1_3]

theorem p5c130Cert_tet1 : p5c130Cert.tetRow ⟨1, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_c2_0 : p5c130Cert.sepCell ⟨2, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_c2_1 : p5c130Cert.sepCell ⟨2, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_c2_2 : p5c130Cert.sepCell ⟨2, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

end P5C130

end GoldbergRevisited
