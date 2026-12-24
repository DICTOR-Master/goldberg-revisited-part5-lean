module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5K25g  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 9-XXVI (Koch 9/10-2), a Dirichlet region of the group I-43m, fills space

M. Goldberg, "On the space-filling enneahedra", Geom. Dedicata 12 (1982), table: 9-XXVI, Koch 9/10-2, 17 edges, 72-127.

The polyhedron is E. Koch's (Wirkungsbereichspolyeder und Wirkungsbereichsteilungen zu kubischen Gitterkomplexen, Dissertation,
Marburg 1972; E. Koch and W. Fischer, Z. Kristallogr. 135 (1972) 73). Goldberg (Geom. Dedicata 12 (1982), Section 4 and table)
lists it with Koch's number and prints no coordinates. Here it is rebuilt from the definition, the Dirichlet region of one point
of an orbit of a cubic space group; the identification with Koch's number rests on Goldberg's formula, number of edges and
stated symmetry (`koch_wb.py`, `koch_check.py`, `gen_p5_koch.py` of the Part V study).

**The piece**: the Dirichlet region of the point `(1/12, 1/3, 1/3)` in its orbit under the cubic space group I-43m (no. 217; cubic cell
edge 1): 10 corners, 17 edges, 72-127 (exact).

* the tiling: the 12 points of the orbit in a primitive cell give 12 motions of the group, and the primitive lattice the
  translations; certificate `p5k26Cert`, checked by the kernel in parts (the rows of the separation check are spread over
  the modules `P5K26`, `P5K26b`, ... so that each module stays small).

DICTO, with Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set

section P5K26

/-- the corners of the Dirichlet region -/
def p5k26Corners : List Q3 := [![-1/7, 3/7, 3/7], ![0, 0, 0], ![0, 1/4, 1/2], ![0, 1/2, 1/4], ![0, 1/2, 1/2], ![1/14, 1/14, 5/14], ![1/14, 5/14, 1/14], ![1/7, 3/7, 4/7], ![1/7, 4/7, 3/7], ![1/2, 1/2, 1/2]]

/-- one motion of the space group for each of the 12 points of the orbit in a primitive cell -/
def p5k26Mots : Fin 12 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![0, -1, 0], ![-1, 0, 0]], ![-1/2, 1/2, 1/2]⟩,
  ⟨![![0, 0, 1], ![-1, 0, 0], ![0, -1, 0]], ![-1/2, 1/2, 1/2]⟩,
  ⟨![![-1, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![0, 0, 1]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, 1, 0]⟩,
  ⟨![![0, -1, 0], ![0, 0, 1], ![-1, 0, 0]], ![1/2, -1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, 1]], ![1/2, 1/2, -1/2]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, -1]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![1/2, 1/2, 1/2]⟩]

def p5k26Cert : Cert where
  corners := p5k26Corners
  m := 12
  mot := p5k26Mots
  basis := ![![-1/2, 1/2, 1/2], ![1/2, -1/2, 1/2], ![1/2, 1/2, -1/2]]
  reach := 1
  normals := [![0, 1, -1], ![1, -1, 0], ![0, 1, 1], ![1, 1, 0], ![1, 0, -1], ![1, 0, 1], ![1, -2, -7], ![7, -2, 1], ![7, 1, -2], ![1, 7, -2], ![1, -2, 7], ![2, -7, -1], ![2, 7, 1], ![2, -1, -7], ![2, 1, 7], ![7, -1, 2], ![7, 2, -1], ![1, 2, 7], ![1, -7, -2], ![2, -7, 1], ![2, 1, -7], ![1, 2, -7], ![1, -7, 2], ![7, -2, -1], ![7, 2, 1], ![7, -1, -2], ![7, 1, 2], ![2, -1, 7], ![2, 7, -1], ![1, 7, 2], ![3, 2, -1], ![3, -1, 2], ![1, 0, -2], ![1, -2, 0], ![1, -2, 3], ![1, 3, -2], ![2, 1, -3], ![1, 2, 3], ![2, 3, 1], ![0, 2, -1], ![2, 0, 1], ![2, -3, 1], ![1, 3, 2], ![2, 1, 3], ![0, 1, -2], ![2, 1, 0], ![1, -3, -2], ![1, 2, 0], ![3, -2, -1], ![3, 1, 2], ![1, -2, -3], ![1, 0, 2], ![3, -1, -2], ![3, 2, 1], ![2, 0, -1], ![1, 2, -3], ![2, 3, -1], ![0, 2, 1], ![2, -1, -3], ![2, -1, 0], ![2, -1, 3], ![1, -3, 2], ![0, 1, 2], ![2, -3, -1], ![3, 1, -2], ![3, -2, 1], ![1, 3, -12], ![1, -12, 3], ![12, 3, 1], ![3, 12, -1], ![12, 1, 3], ![3, -1, 12], ![1, 12, 3], ![1, -3, -12], ![1, 3, 12], ![1, -12, -3], ![3, 12, 1], ![12, 3, -1], ![3, -12, -1], ![12, -3, 1], ![3, 1, 12], ![12, -1, 3], ![3, -1, -12], ![12, 1, -3], ![12, -1, -3], ![3, 1, -12], ![12, -3, -1], ![3, -12, 1], ![1, -3, 12], ![1, 12, -3]]
  tets := [(0, 1, 5, 9), (0, 1, 6, 9), (0, 2, 5, 9), (0, 2, 9, 7), (0, 3, 6, 9), (0, 3, 9, 8), (0, 4, 7, 9), (0, 4, 9, 8)]

theorem p5k26Cert_rest : (p5k26Cert.orthoOK && p5k26Cert.normalsOK && p5k26Cert.detOK && p5k26Cert.tetsIdxOK &&
    p5k26Cert.tetSepOK && p5k26Cert.volOK) = true := by decide +kernel

theorem p5k26Cert_reach0 : (p5k26Cert.allCorners.all fun u => p5k26Cert.allCorners.all fun w =>
    decide (dotQ (p5k26Cert.dual 0) u - dotQ (p5k26Cert.dual 0) w < ((p5k26Cert.reach : ℚ) + 1) * p5k26Cert.delta)) = true := by
  decide +kernel

theorem p5k26Cert_reach1 : (p5k26Cert.allCorners.all fun u => p5k26Cert.allCorners.all fun w =>
    decide (dotQ (p5k26Cert.dual 1) u - dotQ (p5k26Cert.dual 1) w < ((p5k26Cert.reach : ℚ) + 1) * p5k26Cert.delta)) = true := by
  decide +kernel

theorem p5k26Cert_reach2 : (p5k26Cert.allCorners.all fun u => p5k26Cert.allCorners.all fun w =>
    decide (dotQ (p5k26Cert.dual 2) u - dotQ (p5k26Cert.dual 2) w < ((p5k26Cert.reach : ℚ) + 1) * p5k26Cert.delta)) = true := by
  decide +kernel

theorem p5k26Cert_row0 : p5k26Cert.sepRow ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k26Cert_row1 : p5k26Cert.sepRow ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k26Cert_row2 : p5k26Cert.sepRow ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k26Cert_row3 : p5k26Cert.sepRow ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k26Cert_row4 : p5k26Cert.sepRow ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k26Cert_row5 : p5k26Cert.sepRow ⟨5, by decide⟩ = true := by decide +kernel

end P5K26

end GoldbergRevisited
