module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5TetRow
public import GoldbergRevisited.P5K24b  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 9-XXV (Koch 9/8-2), a Dirichlet region of the group Fm-3c, fills space

M. Goldberg, "On the space-filling enneahedra", Geom. Dedicata 12 (1982), table: 9-XXV, Koch 9/8-2, 15 edges, 36-305.

The polyhedron is E. Koch's (Wirkungsbereichspolyeder und Wirkungsbereichsteilungen zu kubischen Gitterkomplexen, Dissertation,
Marburg 1972; E. Koch and W. Fischer, Z. Kristallogr. 135 (1972) 73). Goldberg (Geom. Dedicata 12 (1982), Section 4 and table)
lists it with Koch's number and prints no coordinates. Here it is rebuilt from the definition, the Dirichlet region of one point
of an orbit of a cubic space group; the identification with Koch's number rests on Goldberg's formula, number of edges and
stated symmetry (`koch_wb.py`, `koch_check.py`, `gen_p5_koch.py` of the Part V study).

**The piece**: the Dirichlet region of the point `(1/12, 1/6, 1/4)` in its orbit under the cubic space group Fm-3c (no. 226; cubic cell
edge 1): 8 corners, 15 edges, 36-305 (exact).

* the tiling: the 24 points of the orbit in a primitive cell give 24 motions of the group, and the primitive lattice the
  translations; certificate `p5k25Cert`, checked by the kernel in parts (the rows of the separation check are spread over
  the modules `P5K25`, `P5K25b`, ... so that each module stays small).

DICTO, with Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set

section P5K25

/-- the corners of the Dirichlet region -/
def p5k25Corners : List Q3 := [![-1/20, 3/20, 1/4], ![0, 0, 0], ![0, 0, 1/2], ![0, 1/4, 1/4], ![1/20, 1/4, 3/20], ![1/20, 1/4, 7/20], ![3/20, 1/20, 1/4], ![1/4, 1/4, 1/4]]

/-- one motion of the space group for each of the 24 points of the orbit in a primitive cell -/
def p5k25Mots : Fin 24 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![-1/2, 1/2, 1/2]⟩,
  ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]], ![-1/2, 0, 1/2]⟩,
  ⟨![![0, 0, -1], ![-1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, -1], ![0, 1, 0], ![-1, 0, 0]], ![0, 0, 1/2]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]], ![0, 1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, -1]], ![0, 0, 1/2]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![0, 1/2, 1/2]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![0, 0, 1/2]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![0, 1/2, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![0, 1/2, 1/2]⟩,
  ⟨![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![0, 1/2, 1/2]⟩,
  ⟨![![0, 1, 0], ![-1, 0, 0], ![0, 0, -1]], ![0, 0, 1/2]⟩,
  ⟨![![0, 1, 0], ![0, 0, -1], ![1, 0, 0]], ![0, 1/2, 0]⟩,
  ⟨![![0, 1, 0], ![0, 0, -1], ![-1, 0, 0]], ![0, 1/2, 1/2]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![1, 0, 0]], ![1/2, 0, 0]⟩,
  ⟨![![0, 0, -1], ![1, 0, 0], ![0, 1, 0]], ![1/2, 0, 0]⟩,
  ⟨![![0, 0, -1], ![1, 0, 0], ![0, -1, 0]], ![1/2, 0, 1/2]⟩,
  ⟨![![0, 0, -1], ![-1, 0, 0], ![0, -1, 0]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![0, 0, -1], ![-1, 0, 0]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![1/2, 0, 1/2]⟩]

noncomputable def p5k25Cert : Cert where
  corners := p5k25Corners
  m := 24
  mot := p5k25Mots
  basis := ![![1/2, -1/2, 0], ![1/2, 1/2, 0], ![0, 1/2, 1/2]]
  reach := 1
  normals := [![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, -3, 2], ![1, -2, 3], ![3, -1, 2], ![2, 1, 3], ![2, 3, -1], ![2, 3, 1], ![3, -2, 1], ![3, 1, -2], ![1, 2, -3], ![1, 3, -2], ![3, 2, -1], ![2, -1, 3], ![2, -1, 1], ![1, -2, -1], ![2, 1, -1], ![1, -1, -2], ![1, 1, -2], ![1, 1, 2], ![1, -2, 1], ![1, 2, 1], ![2, -1, -1], ![2, 1, 1], ![1, 2, -1], ![1, -1, 2], ![1, -3, -2], ![1, 2, 3], ![3, -1, -2], ![2, -1, -3], ![2, -3, 1], ![2, -3, -1], ![3, 2, 1], ![3, 1, 2], ![1, -2, -3], ![1, 3, 2], ![3, -2, -1], ![2, 1, -3], ![3, 1, 0], ![1, -3, 0], ![3, 0, -1], ![1, 0, 3], ![3, -1, 0], ![1, 3, 0], ![0, 1, 3], ![0, 3, -1], ![0, 3, 1], ![0, 1, -3], ![1, 0, -3], ![3, 0, 1]]
  tets := [(0, 1, 2, 6), (0, 1, 4, 7), (0, 1, 6, 7), (0, 2, 5, 7), (0, 2, 6, 7), (0, 3, 4, 7), (0, 3, 7, 5)]

theorem p5k25Cert_rest0 : (p5k25Cert.orthoOK && p5k25Cert.normalsOK && p5k25Cert.detOK && p5k25Cert.tetsIdxOK &&
    p5k25Cert.volOK) = true := by decide +kernel

theorem p5k25Cert_reach0 : (p5k25Cert.allCorners.all fun u => p5k25Cert.allCorners.all fun w =>
    decide (dotQ (p5k25Cert.dual 0) u - dotQ (p5k25Cert.dual 0) w < ((p5k25Cert.reach : ℚ) + 1) * p5k25Cert.delta)) = true := by
  decide +kernel

theorem p5k25Cert_reach1 : (p5k25Cert.allCorners.all fun u => p5k25Cert.allCorners.all fun w =>
    decide (dotQ (p5k25Cert.dual 1) u - dotQ (p5k25Cert.dual 1) w < ((p5k25Cert.reach : ℚ) + 1) * p5k25Cert.delta)) = true := by
  decide +kernel

theorem p5k25Cert_reach2 : (p5k25Cert.allCorners.all fun u => p5k25Cert.allCorners.all fun w =>
    decide (dotQ (p5k25Cert.dual 2) u - dotQ (p5k25Cert.dual 2) w < ((p5k25Cert.reach : ℚ) + 1) * p5k25Cert.delta)) = true := by
  decide +kernel

theorem p5k25Cert_c0_0 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_1 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_2 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_3 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_4 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_5 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_6 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_7 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_8 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_9 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_10 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_11 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_12 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_13 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_14 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_15 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_16 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_17 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_18 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_19 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_20 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_21 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_22 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c0_23 : p5k25Cert.sepCell ⟨0, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row0 : p5k25Cert.sepRow ⟨0, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c0_0, p5k25Cert_c0_1, p5k25Cert_c0_2, p5k25Cert_c0_3, p5k25Cert_c0_4, p5k25Cert_c0_5, p5k25Cert_c0_6, p5k25Cert_c0_7, p5k25Cert_c0_8, p5k25Cert_c0_9, p5k25Cert_c0_10, p5k25Cert_c0_11, p5k25Cert_c0_12, p5k25Cert_c0_13, p5k25Cert_c0_14, p5k25Cert_c0_15, p5k25Cert_c0_16, p5k25Cert_c0_17, p5k25Cert_c0_18, p5k25Cert_c0_19, p5k25Cert_c0_20, p5k25Cert_c0_21, p5k25Cert_c0_22, p5k25Cert_c0_23]

theorem p5k25Cert_tet0 : p5k25Cert.tetRow ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_0 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_1 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_2 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_3 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_4 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_5 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_6 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_7 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_8 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_9 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_10 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_11 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_12 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_13 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_14 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_15 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_16 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_17 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_18 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_19 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_20 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_21 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_22 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c1_23 : p5k25Cert.sepCell ⟨1, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_row1 : p5k25Cert.sepRow ⟨1, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5k25Cert_c1_0, p5k25Cert_c1_1, p5k25Cert_c1_2, p5k25Cert_c1_3, p5k25Cert_c1_4, p5k25Cert_c1_5, p5k25Cert_c1_6, p5k25Cert_c1_7, p5k25Cert_c1_8, p5k25Cert_c1_9, p5k25Cert_c1_10, p5k25Cert_c1_11, p5k25Cert_c1_12, p5k25Cert_c1_13, p5k25Cert_c1_14, p5k25Cert_c1_15, p5k25Cert_c1_16, p5k25Cert_c1_17, p5k25Cert_c1_18, p5k25Cert_c1_19, p5k25Cert_c1_20, p5k25Cert_c1_21, p5k25Cert_c1_22, p5k25Cert_c1_23]

theorem p5k25Cert_tet1 : p5k25Cert.tetRow ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_0 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_1 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_2 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_3 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_4 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_5 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_6 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_7 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_8 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_9 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_10 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_11 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_12 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5k25Cert_c2_13 : p5k25Cert.sepCell ⟨2, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

end P5K25

end GoldbergRevisited
