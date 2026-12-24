module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5TetRow
public import GoldbergFurther.P5KDi

@[expose] public section

/-!
# The further nine-faced space-filler 1026-135, a Dirichlet region of the group I4_132, fills space

A nine-faced Dirichlet region of a cubic space group met in the search for Koch's regions (`koch_scan.py` of the Part V study).
It is not in Goldberg's table; it may occur in Koch's dissertation (1972), which we have not seen.

**The piece**: the Dirichlet region of the point `(1/24, 5/24, 7/24)` in its orbit under the cubic space group I4_132 (no. 214; cubic cell
edge 1): 9 corners, 16 edges, 1026-135 (exact).

* the tiling: the 24 points of the orbit in a primitive cell give 24 motions of the group, and the primitive lattice the
  translations; certificate `p5keCert`, checked by the kernel in parts (the rows of the separation check are spread over
  the modules `P5KE`, `P5KEb`, ... so that each module stays small).

DICTO, with Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set

section P5KE

/-- the corners of the Dirichlet region -/
def p5keCorners : List Q3 := [![-1/8, 1/8, 3/8], ![-1/8, 1/8, 5/8], ![-1/24, 5/24, 1/8], ![1/24, 7/24, 1/8], ![1/8, 1/24, 7/24], ![1/8, 1/8, 1/8], ![1/8, 3/8, 3/8], ![1/8, 3/8, 5/8], ![3/8, 3/8, 3/8]]

/-- one motion of the space group for each of the 24 points of the orbit in a primitive cell -/
def p5keMots : Fin 24 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]], ![-3/4, 1/4, -1/4]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], ![-1/4, 1/4, -1/4]⟩,
  ⟨![![0, 0, -1], ![-1, 0, 0], ![0, 1, 0]], ![0, 1/2, 0]⟩,
  ⟨![![0, 0, -1], ![1, 0, 0], ![0, -1, 0]], ![0, 1/2, 1/2]⟩,
  ⟨![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![-1/4, -3/4, 1/4]⟩,
  ⟨![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]], ![0, 1/2, 0]⟩,
  ⟨![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![-1/4, 3/4, 1/4]⟩,
  ⟨![![0, -1, 0], ![0, 0, 1], ![-1, 0, 0]], ![0, 1/2, 1/2]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![0, -1/2, 1/2]⟩,
  ⟨![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]], ![1/4, -1/4, 1/4]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]], ![1/4, 1/4, 1/4]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, 1/2, 0]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![0, 0, 1/2]⟩,
  ⟨![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]], ![-1/4, 1/4, 1/4]⟩,
  ⟨![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]], ![-1/4, 3/4, 1/4]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![1/4, 1/4, 1/4]⟩,
  ⟨![![-1, 0, 0], ![0, 0, 1], ![0, 1, 0]], ![1/4, -1/4, 1/4]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![0, 0, -1], ![-1, 0, 0]], ![0, 1, 1/2]⟩,
  ⟨![![0, 0, 1], ![-1, 0, 0], ![0, -1, 0]], ![0, 0, 1/2]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]], ![1/4, 3/4, 3/4]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![3/4, 3/4, 3/4]⟩]

noncomputable def p5keCert : Cert where
  corners := p5keCorners
  m := 24
  mot := p5keMots
  basis := ![![1, 0, 0], ![0, 1, 0], ![1/2, 1/2, 1/2]]
  reach := 1
  normals := [![0, 0, 1], ![0, 1, 0], ![1, 0, 0], ![1, 2, 1], ![2, 1, -1], ![1, -1, -2], ![2, -1, 1], ![1, -1, 2], ![2, -1, -1], ![1, 1, -2], ![1, -2, 1], ![1, -2, -1], ![1, 2, -1], ![1, 1, 2], ![2, 1, 1], ![2, 1, 2], ![1, -2, 2], ![1, -2, -2], ![2, 2, -1], ![2, -2, 1], ![1, 2, -2], ![2, -1, -2], ![2, 2, 1], ![1, -2, 0], ![2, 1, 0], ![0, 1, 2], ![1, 0, 2], ![2, 0, 1], ![1, 0, -2], ![2, 0, -1], ![1, 2, 0], ![2, -1, 2], ![0, 2, -1], ![2, 1, -2], ![0, 2, 1], ![2, -2, -1], ![1, 2, 2], ![0, 1, -2], ![2, -1, 0], ![1, -2, 5], ![3, -6, -2], ![2, 1, -5], ![6, 3, 2], ![2, 1, 5], ![6, 3, -2], ![5, 1, 2], ![2, -3, -6], ![5, -1, -2], ![2, 3, 6], ![1, 5, 2], ![3, -2, 6], ![2, -5, 1], ![6, 2, 3], ![1, -5, -2], ![3, 2, -6], ![2, 5, -1], ![6, -2, -3], ![1, 2, 5], ![3, 6, -2], ![5, 2, -1], ![2, -6, 3], ![5, -2, 1], ![2, 6, -3], ![1, -2, -5], ![3, -6, 2], ![1, 2, -5], ![3, 6, 2], ![5, -2, -1], ![2, 6, 3], ![5, 2, 1], ![2, -6, -3], ![1, 5, -2], ![3, -2, -6], ![1, -5, 2], ![3, 2, 6], ![2, -5, -1], ![6, 2, -3], ![2, 5, 1], ![6, -2, 3], ![5, -1, 2], ![2, 3, -6], ![5, 1, -2], ![2, -3, 6], ![2, -1, 5], ![6, -3, -2], ![2, -1, -5], ![6, -3, 2], ![1, -1, 1], ![1, 1, -1], ![1, 1, 1], ![1, -1, -1], ![1, -1, 0], ![1, 3, 0], ![0, 3, -1], ![3, -1, 0], ![1, 1, 0], ![3, 0, -1], ![3, 0, 1], ![0, 1, 1], ![0, 1, -3], ![1, 0, 3], ![1, 0, -3], ![1, 0, 1], ![0, 1, 3], ![1, 0, -1], ![3, 1, 0], ![0, 3, 1], ![1, -3, 0], ![0, 1, -1], ![2, 1, -3], ![3, -2, -1], ![2, 3, 1], ![1, -2, -3], ![1, -2, 3], ![2, 3, -1], ![1, -3, -2], ![3, -2, 1], ![1, 3, 2], ![3, 2, -1], ![2, -3, -1], ![3, -1, 2], ![2, 1, 3], ![3, 1, -2], ![2, -1, -3], ![3, 1, 2], ![1, 2, -3], ![3, -1, -2], ![2, -1, 3], ![3, 2, 1], ![1, 2, 3], ![2, -3, 1], ![1, -3, 2], ![1, 3, -2]]
  tets := [(0, 1, 4, 8), (0, 1, 8, 7), (0, 2, 3, 5), (0, 3, 5, 8), (0, 3, 6, 8), (0, 4, 5, 8), (0, 6, 7, 8)]

theorem p5keCert_rest0 : (p5keCert.orthoOK && p5keCert.normalsOK && p5keCert.detOK && p5keCert.tetsIdxOK &&
    p5keCert.volOK) = true := by decide +kernel

theorem p5keCert_reach0 : (p5keCert.allCorners.all fun u => p5keCert.allCorners.all fun w =>
    decide (dotQ (p5keCert.dual 0) u - dotQ (p5keCert.dual 0) w < ((p5keCert.reach : ℚ) + 1) * p5keCert.delta)) = true := by
  decide +kernel

theorem p5keCert_reach1 : (p5keCert.allCorners.all fun u => p5keCert.allCorners.all fun w =>
    decide (dotQ (p5keCert.dual 1) u - dotQ (p5keCert.dual 1) w < ((p5keCert.reach : ℚ) + 1) * p5keCert.delta)) = true := by
  decide +kernel

theorem p5keCert_reach2 : (p5keCert.allCorners.all fun u => p5keCert.allCorners.all fun w =>
    decide (dotQ (p5keCert.dual 2) u - dotQ (p5keCert.dual 2) w < ((p5keCert.reach : ℚ) + 1) * p5keCert.delta)) = true := by
  decide +kernel

theorem p5keCert_c0_0 : p5keCert.sepCell ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5keCert_c0_1 : p5keCert.sepCell ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5keCert_c0_2 : p5keCert.sepCell ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5keCert_c0_3 : p5keCert.sepCell ⟨0, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5keCert_c0_4 : p5keCert.sepCell ⟨0, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5keCert_c0_5 : p5keCert.sepCell ⟨0, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5keCert_c0_6 : p5keCert.sepCell ⟨0, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5keCert_c0_7 : p5keCert.sepCell ⟨0, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5keCert_c0_8 : p5keCert.sepCell ⟨0, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5keCert_c0_9 : p5keCert.sepCell ⟨0, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5keCert_c0_10 : p5keCert.sepCell ⟨0, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5keCert_c0_11 : p5keCert.sepCell ⟨0, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5keCert_c0_12 : p5keCert.sepCell ⟨0, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5keCert_c0_13 : p5keCert.sepCell ⟨0, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5keCert_c0_14 : p5keCert.sepCell ⟨0, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

end P5KE

end GoldbergRevisited
