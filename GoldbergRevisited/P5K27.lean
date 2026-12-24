module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5TetRow
public import GoldbergRevisited.P5K26b  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 9-XXVII (Koch 9/12-2), a Dirichlet region of the group I-43m, fills space

M. Goldberg, "On the space-filling enneahedra", Geom. Dedicata 12 (1982), table: 9-XXVII, Koch 9/12-2, 19 edges, 1080-2(10).

The polyhedron is E. Koch's (Wirkungsbereichspolyeder und Wirkungsbereichsteilungen zu kubischen Gitterkomplexen, Dissertation,
Marburg 1972; E. Koch and W. Fischer, Z. Kristallogr. 135 (1972) 73). Goldberg (Geom. Dedicata 12 (1982), Section 4 and table)
lists it with Koch's number and prints no coordinates. Here it is rebuilt from the definition, the Dirichlet region of one point
of an orbit of a cubic space group; the identification with Koch's number rests on Goldberg's formula, number of edges and
stated symmetry (`koch_wb.py`, `koch_check.py`, `gen_p5_koch.py` of the Part V study).

**The piece**: the Dirichlet region of the point `(1/12, 1/12, 1/4)` in its orbit under the cubic space group I-43m (no. 217; cubic cell
edge 1): 12 corners, 19 edges, 1080-2(10) (exact).

* the tiling: the 12 points of the orbit in a primitive cell give 12 motions of the group, and the primitive lattice the
  translations; certificate `p5k27Cert`, checked by the kernel in parts (the rows of the separation check are spread over
  the modules `P5K27`, `P5K27b`, ... so that each module stays small).

DICTO, with Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set

section P5K27

/-- the corners of the Dirichlet region -/
def p5k27Corners : List Q3 := [![-1/5, 1/5, 1/5], ![-3/22, 3/22, 5/11], ![0, 0, 0], ![0, 0, 1/2], ![0, 1/4, 1/2], ![1/22, 4/11, 4/11], ![3/22, -3/22, 5/11], ![3/22, 3/22, 6/11], ![1/5, -1/5, 1/5], ![1/4, 0, 1/2], ![3/10, 3/10, 3/10], ![4/11, 1/22, 4/11]]

/-- one motion of the space group for each of the 12 points of the orbit in a primitive cell -/
def p5k27Mots : Fin 12 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![0, 0, -1], ![-1, 0, 0]], ![-1/2, 1/2, 1/2]⟩,
  ⟨![![0, 1, 0], ![-1, 0, 0], ![0, 0, -1]], ![-1/2, 1/2, 1/2]⟩,
  ⟨![![0, 0, -1], ![-1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, -1], ![0, 1, 0], ![-1, 0, 0]], ![1/2, -1/2, 1/2]⟩,
  ⟨![![0, 0, 1], ![-1, 0, 0], ![0, -1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![1/2, -1/2, 1/2]⟩]

noncomputable def p5k27Cert : Cert where
  corners := p5k27Corners
  m := 12
  mot := p5k27Mots
  basis := ![![-1/2, 1/2, 1/2], ![1/2, -1/2, 1/2], ![1/2, 1/2, -1/2]]
  reach := 1
  normals := [![4, 21, -5], ![17, 5, -8], ![8, -3, -26], ![5, 17, -8], ![5, -8, 17], ![17, -8, 5], ![8, 26, -3], ![5, -21, 4], ![5, 8, -17], ![11, 3, -1], ![8, -5, -17], ![12, -7, -11], ![3, 8, 26], ![3, -26, -8], ![214, -333, 38], ![22, 17, 24], ![8, 26, 3], ![3, 26, -8], ![12, 11, -7], ![26, -8, 3], ![3, -8, 26], ![0, 2, -3], ![0, 3, -2], ![38, 333, -214], ![21, -4, -5], ![5, -2, -2], ![38, 214, -333], ![11, -7, -12], ![5, -4, -21], ![24, 17, -22], ![2, -2, 5], ![5, -2, 2], ![2, 2, 5], ![26, -3, 8], ![5, 2, 2], ![22, -24, -17], ![11, -7, 12], ![12, 7, -11], ![16, 9, -7], ![3, -2, 0], ![2, 0, -3], ![7, 9, 16], ![7, 12, -11], ![1, 26, 5], ![37, -6, -22], ![37, 6, -22], ![7, -16, -9], ![5, -26, 1], ![22, -6, -37], ![6, 42, 19], ![7, 11, -12], ![6, 22, -37], ![42, -6, -19], ![13, -16, 14], ![19, 6, -42], ![16, -13, -14], ![38, -333, 214], ![38, -214, 333], ![26, -1, -5], ![6, 37, -22], ![42, 19, 6], ![19, -42, 6], ![1, -5, 26], ![19, -6, -42], ![19, 42, 6], ![7, 16, -9], ![14, 13, -16], ![26, 3, -8], ![14, -16, 13], ![1, 5, 26], ![7, -9, -16], ![22, -17, -24], ![22, 24, 17], ![5, -26, -1], ![8, 3, 26], ![16, -9, 7], ![17, 8, -5], ![9, 16, -7], ![16, -14, -13], ![8, -26, -3], ![1, -11, -3], ![16, 14, -13], ![2, 2, -5], ![5, -17, -8], ![0, 3, 2], ![22, 24, -17], ![38, -214, -333], ![11, -3, 1], ![7, -12, 11], ![2, 5, -2], ![26, 1, 5], ![4, -21, 5], ![6, -37, 22], ![42, -19, -6], ![11, 1, -3], ![16, -7, 9], ![26, 5, 1], ![4, 5, -21], ![3, 0, -2], ![24, -22, 17], ![214, 38, -333], ![3, -1, -11], ![12, -11, -7], ![9, -7, 16], ![21, -5, -4], ![37, -22, -6], ![17, -22, 24], ![333, -38, -214], ![1, -3, 11], ![11, -12, 7], ![2, -5, -2], ![5, 1, 26], ![22, -37, 6], ![6, 19, -42], ![1, -11, 3], ![16, 14, 13], ![7, 16, 9], ![5, -4, 21], ![22, -6, 37], ![5, -17, 8], ![6, 42, -19], ![1, 3, -11], ![11, 12, -7], ![16, 13, 14], ![2, 5, 2], ![5, -1, -26], ![5, 21, -4], ![22, 37, -6], ![6, -19, 42], ![14, -13, 16], ![2, -5, 2], ![3, 2, 0], ![24, -17, 22], ![214, 333, -38], ![3, -11, -1], ![13, 14, -16], ![5, 2, -2], ![8, -17, -5], ![2, -3, 0], ![17, 24, -22], ![333, -214, -38], ![3, 1, -11], ![13, 16, 14], ![9, 7, 16], ![21, 5, -4], ![37, 22, -6], ![17, 22, 24], ![8, 5, -17], ![333, 38, -214], ![3, 11, -1], ![13, -14, -16], ![9, -16, -7], ![21, 4, -5], ![2, 3, 0], ![17, -24, -22], ![1, -26, 5], ![8, 17, -5], ![333, 214, -38], ![1, 11, -3], ![11, 7, -12], ![2, -2, -5], ![5, 4, -21], ![22, 6, -37], ![5, 26, 1], ![6, -42, 19], ![1, -1, 0], ![1, 0, 1], ![0, 1, -1], ![0, 1, 1], ![1, 1, 0], ![1, 0, -1], ![2, -2, -1], ![1, 2, 2], ![2, -2, 1], ![2, 1, 2], ![1, -2, -2], ![2, -1, 2], ![2, 2, 1], ![2, -1, -2], ![2, 2, -1], ![2, 1, -2], ![1, 2, -2], ![1, -2, 2], ![1, 0, -3], ![0, 1, -3], ![1, 3, 0], ![0, 3, -1], ![1, 0, 3], ![3, 0, 1], ![3, -1, 0], ![0, 3, 1], ![1, -3, 0], ![0, 1, 3], ![3, 1, 0], ![3, 0, -1]]
  tets := [(0, 1, 3, 7), (0, 1, 7, 4), (0, 2, 8, 11), (0, 2, 11, 10), (0, 3, 6, 9), (0, 3, 9, 7), (0, 4, 5, 10), (0, 4, 10, 7), (0, 6, 8, 11), (0, 6, 11, 9), (0, 7, 9, 11), (0, 7, 11, 10)]

theorem p5k27Cert_rest0 : (p5k27Cert.orthoOK && p5k27Cert.normalsOK && p5k27Cert.detOK && p5k27Cert.tetsIdxOK &&
    p5k27Cert.volOK) = true := by decide +kernel

theorem p5k27Cert_reach0 : (p5k27Cert.allCorners.all fun u => p5k27Cert.allCorners.all fun w =>
    decide (dotQ (p5k27Cert.dual 0) u - dotQ (p5k27Cert.dual 0) w < ((p5k27Cert.reach : ℚ) + 1) * p5k27Cert.delta)) = true := by
  decide +kernel

theorem p5k27Cert_reach1 : (p5k27Cert.allCorners.all fun u => p5k27Cert.allCorners.all fun w =>
    decide (dotQ (p5k27Cert.dual 1) u - dotQ (p5k27Cert.dual 1) w < ((p5k27Cert.reach : ℚ) + 1) * p5k27Cert.delta)) = true := by
  decide +kernel

theorem p5k27Cert_reach2 : (p5k27Cert.allCorners.all fun u => p5k27Cert.allCorners.all fun w =>
    decide (dotQ (p5k27Cert.dual 2) u - dotQ (p5k27Cert.dual 2) w < ((p5k27Cert.reach : ℚ) + 1) * p5k27Cert.delta)) = true := by
  decide +kernel

theorem p5k27Cert_c0_0 : p5k27Cert.sepCell ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c0_1 : p5k27Cert.sepCell ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c0_2 : p5k27Cert.sepCell ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c0_3 : p5k27Cert.sepCell ⟨0, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c0_4 : p5k27Cert.sepCell ⟨0, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c0_5 : p5k27Cert.sepCell ⟨0, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c0_6 : p5k27Cert.sepCell ⟨0, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c0_7 : p5k27Cert.sepCell ⟨0, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c0_8 : p5k27Cert.sepCell ⟨0, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k27Cert_c0_9 : p5k27Cert.sepCell ⟨0, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

end P5K27

end GoldbergRevisited
