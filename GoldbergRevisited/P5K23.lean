module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5Join  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 9-XXIII (Koch 9/10-1), a Dirichlet region of the group I4_132, fills space

M. Goldberg, "On the space-filling enneahedra", Geom. Dedicata 12 (1982), table: 9-XXIII, Koch 9/10-1, 17 edges, 234-46.

The polyhedron is E. Koch's (Wirkungsbereichspolyeder und Wirkungsbereichsteilungen zu kubischen Gitterkomplexen, Dissertation,
Marburg 1972; E. Koch and W. Fischer, Z. Kristallogr. 135 (1972) 73). Goldberg (Geom. Dedicata 12 (1982), Section 4 and table)
lists it with Koch's number and prints no coordinates. Here it is rebuilt from the definition, the Dirichlet region of one point
of an orbit of a cubic space group; the identification with Koch's number rests on Goldberg's formula, number of edges and
stated symmetry (`koch_wb.py`, `koch_check.py`, `gen_p5_koch.py` of the Part V study).

**The piece**: the Dirichlet region of the point `(0, 0, 1/4)` in its orbit under the cubic space group I4_132 (no. 214; cubic cell
edge 1): 10 corners, 17 edges, 234-46 (exact).

* the tiling: the 12 points of the orbit in a primitive cell give 12 motions of the group, and the primitive lattice the
  translations; certificate `p5k23Cert`, checked by the kernel in parts (the rows of the separation check are spread over
  the modules `P5K23`, `P5K23b`, ... so that each module stays small).

DICTO, with Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set

section P5K23

/-- the corners of the Dirichlet region -/
def p5k23Corners : List Q3 := [![-3/8, -1/8, 1/8], ![-3/8, 1/8, 3/8], ![-1/8, -1/8, -1/8], ![-1/8, -1/8, 3/8], ![-1/8, 1/8, 1/8], ![-1/8, 1/8, 5/8], ![1/8, -1/8, 1/8], ![1/8, -1/8, 3/8], ![1/8, 1/8, 1/8], ![1/8, 1/8, 3/8]]

/-- one motion of the space group for each of the 12 points of the orbit in a primitive cell -/
def p5k23Mots : Fin 12 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![-1/4, -1/4, 3/4]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], ![-1/4, 1/4, -1/4]⟩,
  ⟨![![0, 0, -1], ![-1, 0, 0], ![0, 1, 0]], ![0, 1/2, 0]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, -1/2, 0]⟩,
  ⟨![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]], ![1/4, -1/4, 1/4]⟩,
  ⟨![![0, -1, 0], ![0, 0, 1], ![-1, 0, 0]], ![0, -1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]], ![0, 1/2, 0]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]], ![1/4, 1/4, 1/4]⟩,
  ⟨![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![1/4, 1/4, -1/4]⟩,
  ⟨![![0, 0, -1], ![1, 0, 0], ![0, -1, 0]], ![1/2, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![1/4, 1/4, 1/4]⟩]

def p5k23Cert : Cert where
  corners := p5k23Corners
  m := 12
  mot := p5k23Mots
  basis := ![![-1/2, 1/2, 1/2], ![1/2, -1/2, 1/2], ![1/2, 1/2, -1/2]]
  reach := 1
  normals := [![1, -1, 1], ![0, 0, 1], ![0, 1, 0], ![1, 0, 0], ![1, 0, -1], ![0, 1, 1], ![1, 1, 0], ![0, 1, -1], ![1, 0, 1], ![1, -1, 0], ![1, -1, -1], ![1, 1, -1], ![1, 1, 1], ![1, -2, 0], ![1, 0, -2], ![2, -1, 0], ![0, 1, -2], ![2, 1, 0], ![0, 1, 2], ![0, 2, -1], ![2, 0, 1], ![2, 0, -1], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![1, -3, 1], ![1, -2, 1], ![2, -1, -2], ![2, 1, 2], ![1, -2, -2], ![2, 2, -1], ![2, -2, 1], ![1, -1, -3], ![1, -1, -2], ![1, -2, 2], ![1, 3, -2], ![3, 1, -2], ![3, -1, -1], ![2, -1, -1], ![3, -1, 2], ![3, 1, 1], ![2, 1, 1], ![2, -1, 3], ![1, 1, 3], ![1, 1, 2], ![1, 3, 2], ![1, -3, -1], ![1, -2, -1], ![2, 3, 1], ![1, 3, -1], ![1, 2, -1], ![3, 1, -1], ![2, 1, -1], ![3, 2, 1], ![3, -1, 1], ![2, -1, 1], ![3, -2, -1], ![2, -3, -1], ![1, 2, 3], ![2, 1, -3], ![1, 2, -2], ![1, 1, -3], ![1, 1, -2], ![1, -2, 3]]
  tets := [(0, 1, 4, 8), (0, 1, 8, 9), (0, 1, 9, 5), (0, 2, 4, 8), (0, 2, 6, 8), (0, 3, 5, 7), (0, 5, 7, 9), (0, 6, 7, 9), (0, 6, 9, 8)]

theorem p5k23Cert_rest : (p5k23Cert.orthoOK && p5k23Cert.normalsOK && p5k23Cert.detOK && p5k23Cert.tetsIdxOK &&
    p5k23Cert.tetSepOK && p5k23Cert.volOK) = true := by decide +kernel

theorem p5k23Cert_reach0 : (p5k23Cert.allCorners.all fun u => p5k23Cert.allCorners.all fun w =>
    decide (dotQ (p5k23Cert.dual 0) u - dotQ (p5k23Cert.dual 0) w < ((p5k23Cert.reach : ℚ) + 1) * p5k23Cert.delta)) = true := by
  decide +kernel

theorem p5k23Cert_reach1 : (p5k23Cert.allCorners.all fun u => p5k23Cert.allCorners.all fun w =>
    decide (dotQ (p5k23Cert.dual 1) u - dotQ (p5k23Cert.dual 1) w < ((p5k23Cert.reach : ℚ) + 1) * p5k23Cert.delta)) = true := by
  decide +kernel

theorem p5k23Cert_reach2 : (p5k23Cert.allCorners.all fun u => p5k23Cert.allCorners.all fun w =>
    decide (dotQ (p5k23Cert.dual 2) u - dotQ (p5k23Cert.dual 2) w < ((p5k23Cert.reach : ℚ) + 1) * p5k23Cert.delta)) = true := by
  decide +kernel

theorem p5k23Cert_row0 : p5k23Cert.sepRow ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k23Cert_row1 : p5k23Cert.sepRow ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k23Cert_row2 : p5k23Cert.sepRow ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k23Cert_row3 : p5k23Cert.sepRow ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k23Cert_row4 : p5k23Cert.sepRow ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k23Cert_row5 : p5k23Cert.sepRow ⟨5, by decide⟩ = true := by decide +kernel

end P5K23

end GoldbergRevisited
