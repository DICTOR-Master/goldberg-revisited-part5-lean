module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5K23b  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 9-XXIV (Koch 9/8-1), a Dirichlet region of the group I432, fills space

M. Goldberg, "On the space-filling enneahedra", Geom. Dedicata 12 (1982), table: 9-XXIV, Koch 9/8-1, 15 edges, 36-224.

The polyhedron is E. Koch's (Wirkungsbereichspolyeder und Wirkungsbereichsteilungen zu kubischen Gitterkomplexen, Dissertation,
Marburg 1972; E. Koch and W. Fischer, Z. Kristallogr. 135 (1972) 73). Goldberg (Geom. Dedicata 12 (1982), Section 4 and table)
lists it with Koch's number and prints no coordinates. Here it is rebuilt from the definition, the Dirichlet region of one point
of an orbit of a cubic space group; the identification with Koch's number rests on Goldberg's formula, number of edges and
stated symmetry (`koch_wb.py`, `koch_check.py`, `gen_p5_koch.py` of the Part V study).

**The piece**: the Dirichlet region of the point `(1/12, 1/4, 5/12)` in its orbit under the cubic space group I432 (no. 211; cubic cell
edge 1): 8 corners, 15 edges, 36-224 (exact).

* the tiling: the 12 points of the orbit in a primitive cell give 12 motions of the group, and the primitive lattice the
  translations; certificate `p5k24Cert`, checked by the kernel in parts (the rows of the separation check are spread over
  the modules `P5K24`, `P5K24b`, ... so that each module stays small).

DICTO, with Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set

section P5K24

/-- the corners of the Dirichlet region -/
def p5k24Corners : List Q3 := [![-1/8, 1/4, 3/8], ![0, 0, 0], ![0, 0, 1/2], ![0, 1/2, 1/2], ![1/8, 1/4, 5/8], ![1/8, 3/8, 1/4], ![1/4, 1/8, 3/8], ![1/2, 1/2, 1/2]]

/-- one motion of the space group for each of the 12 points of the orbit in a primitive cell -/
def p5k24Mots : Fin 12 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![0, 0, 1]⟩,
  ⟨![![-1, 0, 0], ![0, 0, 1], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]], ![1/2, -1/2, 1/2]⟩,
  ⟨![![0, 0, -1], ![1, 0, 0], ![0, -1, 0]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![0, 0, 1], ![-1, 0, 0]], ![1/2, -1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![1/2, 1/2, -1/2]⟩,
  ⟨![![0, 0, -1], ![-1, 0, 0], ![0, 1, 0]], ![1, 0, 0]⟩]

def p5k24Cert : Cert where
  corners := p5k24Corners
  m := 12
  mot := p5k24Mots
  basis := ![![-1/2, 1/2, 1/2], ![1/2, -1/2, 1/2], ![1/2, 1/2, -1/2]]
  reach := 1
  normals := [![1, 1, -1], ![1, -1, 1], ![0, 1, 2], ![2, 1, 0], ![1, -3, -1], ![2, 0, 1], ![0, 2, -1], ![1, 0, -2], ![1, 3, 1], ![2, 0, -1], ![0, 1, -2], ![1, 0, 2], ![1, -2, 0], ![1, 1, -3], ![1, -1, 3], ![1, 2, 0], ![1, 1, 1], ![1, -1, -2], ![1, -1, -1], ![1, 1, 2], ![1, -2, 1], ![2, -1, 0], ![1, -2, -1], ![0, 2, 1], ![2, -1, -1], ![1, 2, -1], ![2, 1, -1], ![2, 1, 1], ![2, -1, 1], ![1, -4, 3], ![1, -1, -3], ![4, 1, 3], ![3, 4, -1], ![3, -1, 1], ![4, 3, -1], ![4, -1, -3], ![3, 1, 4], ![1, 0, -1], ![1, 1, -2], ![0, 1, -1], ![1, -1, 2], ![1, 1, 0], ![1, 0, 1], ![1, 2, 1], ![0, 1, 1], ![1, -1, 0], ![3, -9, -5], ![1, -3, 5], ![3, 5, -9], ![5, -3, -1], ![5, 3, -9], ![3, 1, 1], ![1, 5, 3], ![3, -1, -1], ![3, 9, -5], ![1, 3, 5], ![3, -7, -1], ![1, 3, -11], ![9, -3, 5], ![3, -1, -5], ![7, 3, -1], ![3, -1, 11], ![1, 4, 3], ![3, 7, -1], ![1, -3, -11], ![1, -5, -3], ![1, -3, 4], ![3, 1, 7], ![1, 11, -3], ![5, 9, 3], ![1, -7, 3], ![11, 3, 1], ![5, -1, 3], ![3, -1, -4], ![1, 3, 7], ![11, 1, -3], ![9, 5, 3], ![3, -5, 1], ![7, -1, -3], ![3, 11, 1], ![9, -5, -3], ![3, 5, -1], ![4, -3, 1], ![7, 1, 3], ![3, -11, -1], ![9, 3, -5], ![3, 1, 5], ![7, -3, 1], ![3, 1, -11], ![3, -5, 9], ![1, 3, -4], ![3, -1, -7], ![1, -11, 3], ![3, 9, 5], ![1, 3, -5], ![1, -4, -3], ![3, -7, 1], ![1, 3, 11], ![5, -3, 9], ![5, 1, -3], ![1, -3, -7], ![11, -1, 3]]
  tets := [(0, 1, 2, 6), (0, 1, 5, 7), (0, 1, 6, 7), (0, 2, 4, 7), (0, 2, 7, 6), (0, 3, 4, 7), (0, 3, 5, 7)]

theorem p5k24Cert_rest : (p5k24Cert.orthoOK && p5k24Cert.normalsOK && p5k24Cert.detOK && p5k24Cert.tetsIdxOK &&
    p5k24Cert.tetSepOK && p5k24Cert.volOK) = true := by decide +kernel

theorem p5k24Cert_reach0 : (p5k24Cert.allCorners.all fun u => p5k24Cert.allCorners.all fun w =>
    decide (dotQ (p5k24Cert.dual 0) u - dotQ (p5k24Cert.dual 0) w < ((p5k24Cert.reach : ℚ) + 1) * p5k24Cert.delta)) = true := by
  decide +kernel

theorem p5k24Cert_reach1 : (p5k24Cert.allCorners.all fun u => p5k24Cert.allCorners.all fun w =>
    decide (dotQ (p5k24Cert.dual 1) u - dotQ (p5k24Cert.dual 1) w < ((p5k24Cert.reach : ℚ) + 1) * p5k24Cert.delta)) = true := by
  decide +kernel

theorem p5k24Cert_reach2 : (p5k24Cert.allCorners.all fun u => p5k24Cert.allCorners.all fun w =>
    decide (dotQ (p5k24Cert.dual 2) u - dotQ (p5k24Cert.dual 2) w < ((p5k24Cert.reach : ℚ) + 1) * p5k24Cert.delta)) = true := by
  decide +kernel

theorem p5k24Cert_row0 : p5k24Cert.sepRow ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k24Cert_row1 : p5k24Cert.sepRow ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k24Cert_row2 : p5k24Cert.sepRow ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k24Cert_row3 : p5k24Cert.sepRow ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k24Cert_row4 : p5k24Cert.sepRow ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k24Cert_row5 : p5k24Cert.sepRow ⟨5, by decide⟩ = true := by decide +kernel

end P5K24

end GoldbergRevisited
