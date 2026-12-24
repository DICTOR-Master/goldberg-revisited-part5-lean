module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5TetRow
public import GoldbergRevisited.P5K27j  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# The further nine-faced space-filler 153-127, a Dirichlet region of the group I2_13, fills space

A nine-faced Dirichlet region of a cubic space group met in the search for Koch's regions (`koch_scan.py` of the Part V study).
It is not in Goldberg's table; it may occur in Koch's dissertation (1972), which we have not seen.

**The piece**: the Dirichlet region of the point `(0, 0, 1/8)` in its orbit under the cubic space group I2_13 (no. 199; cubic cell
edge 1): 10 corners, 17 edges, 153-127 (exact).

* the tiling: the 12 points of the orbit in a primitive cell give 12 motions of the group, and the primitive lattice the
  translations; certificate `p5kaCert`, checked by the kernel in parts (the rows of the separation check are spread over
  the modules `P5KA`, `P5KAb`, ... so that each module stays small).

DICTO, with Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set

section P5KA

/-- the corners of the Dirichlet region -/
def p5kaCorners : List Q3 := [![-1/3, -1/6, 1/6], ![-5/16, 0, 1/4], ![-1/4, -1/4, 1/4], ![-1/4, -3/16, 0], ![-1/4, 0, 0], ![-1/4, 1/4, 1/4], ![-1/6, -1/6, -1/6], ![0, -1/4, 0], ![1/4, -1/4, 1/4], ![1/4, 1/4, 1/4]]

/-- one motion of the space group for each of the 12 points of the orbit in a primitive cell -/
def p5kaMots : Fin 12 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 0, -1], ![1, 0, 0], ![0, -1, 0]], ![0, -1/2, -1/2]⟩,
  ⟨![![0, 0, -1], ![-1, 0, 0], ![0, 1, 0]], ![0, -1/2, 0]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, -1/2, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![0, -1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![0, 0, 1], ![-1, 0, 0]], ![0, -1/2, 1/2]⟩,
  ⟨![![0, 1, 0], ![0, 0, -1], ![-1, 0, 0]], ![0, 0, 1/2]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![0, 0, 1/2]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]], ![0, 1/2, 0]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![-1, 0, 0], ![0, -1, 0]], ![0, 0, 1/2]⟩]

noncomputable def p5kaCert : Cert where
  corners := p5kaCorners
  m := 12
  mot := p5kaMots
  basis := ![![1/2, 1/2, 1/2], ![0, 1, 0], ![0, 0, 1]]
  reach := 1
  normals := [![0, 0, 1], ![0, 1, 0], ![1, 0, 0], ![0, 1, -1], ![1, 0, -1], ![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 0, -7], ![7, 1, 0], ![7, -1, 0], ![1, 0, 7], ![0, 7, 1], ![0, 7, -1], ![0, 1, -5], ![2, 3, 1], ![2, -3, 1], ![5, 0, -1], ![1, -2, 3], ![1, -2, -3], ![5, 0, 1], ![1, 2, -3], ![1, 2, 3], ![0, 1, 5], ![2, 3, -1], ![2, -3, -1], ![1, 5, 0], ![3, -1, 2], ![3, 1, -2], ![3, -1, -2], ![3, 1, 2], ![1, -5, 0], ![2, 15, 1], ![1, -2, 15], ![1, 2, -15], ![2, 15, -1], ![2, -15, 1], ![15, -1, 2], ![15, -1, -2], ![2, -15, -1], ![15, 1, 2], ![15, 1, -2], ![1, 2, 15], ![1, -2, -15], ![2, 0, 1], ![1, -2, 0], ![1, 2, 0], ![2, 0, -1], ![0, 1, -2], ![0, 1, 2], ![4, 9, -19], ![4, -9, 17], ![1, 2, 1], ![2, 6, 1], ![1, 6, -1], ![4, -5, -3], ![19, 4, -9], ![17, -4, -9], ![1, -1, 2], ![1, -2, 6], ![1, 1, -6], ![3, 4, 5], ![19, -4, 9], ![17, 4, 9], ![1, 1, -2], ![1, 2, -6], ![1, -1, 6], ![3, -4, -5], ![4, 9, 19], ![4, -9, -17], ![1, 2, -1], ![2, 6, -1], ![1, 6, 1], ![4, -5, 3], ![4, -9, -19], ![4, 9, 17], ![1, -2, 1], ![2, -6, 1], ![1, -6, -1], ![4, 5, -3], ![9, 19, 4], ![9, 17, -4], ![2, -1, 1], ![6, -1, 2], ![6, 1, 1], ![5, -3, -4], ![9, 19, -4], ![9, 17, 4], ![2, -1, -1], ![6, -1, -2], ![6, 1, -1], ![5, -3, 4], ![4, -9, 19], ![4, 9, -17], ![1, -2, -1], ![2, -6, -1], ![1, -6, 1], ![4, 5, 3], ![9, -19, 4], ![9, -17, -4], ![2, 1, 1], ![6, 1, 2], ![6, -1, 1], ![5, 3, -4], ![9, -19, -4], ![9, -17, 4], ![2, 1, -1], ![6, 1, -2], ![6, -1, -1], ![5, 3, 4], ![19, -4, -9], ![17, 4, -9], ![1, 1, 2], ![1, 2, 6], ![1, -1, -6], ![3, -4, 5], ![19, 4, 9], ![17, -4, 9], ![1, -1, -2], ![1, -2, -6], ![1, 1, 6], ![3, 4, -5], ![4, 1, -3], ![4, -1, 1], ![3, 4, 1], ![1, 4, 1], ![1, -4, -1], ![3, 4, -1], ![1, -3, 4], ![1, -1, 4], ![3, -4, 1], ![1, 3, -4], ![1, 1, -4], ![1, 4, -1], ![4, -1, -1], ![4, 1, 3], ![1, -4, 1], ![4, -1, -3], ![4, 1, 1], ![1, 3, 4], ![4, -1, 3], ![1, 1, 4], ![4, 1, -1], ![3, -4, -1], ![1, -1, -4], ![1, -3, -4]]
  tets := [(0, 1, 2, 8), (0, 1, 8, 9), (0, 1, 9, 5), (0, 2, 3, 6), (0, 2, 6, 7), (0, 2, 7, 8), (0, 4, 5, 9), (0, 4, 9, 6), (0, 6, 7, 8), (0, 6, 8, 9)]

theorem p5kaCert_rest0 : (p5kaCert.orthoOK && p5kaCert.normalsOK && p5kaCert.detOK && p5kaCert.tetsIdxOK &&
    p5kaCert.volOK) = true := by decide +kernel

theorem p5kaCert_reach0 : (p5kaCert.allCorners.all fun u => p5kaCert.allCorners.all fun w =>
    decide (dotQ (p5kaCert.dual 0) u - dotQ (p5kaCert.dual 0) w < ((p5kaCert.reach : ℚ) + 1) * p5kaCert.delta)) = true := by
  decide +kernel

theorem p5kaCert_reach1 : (p5kaCert.allCorners.all fun u => p5kaCert.allCorners.all fun w =>
    decide (dotQ (p5kaCert.dual 1) u - dotQ (p5kaCert.dual 1) w < ((p5kaCert.reach : ℚ) + 1) * p5kaCert.delta)) = true := by
  decide +kernel

theorem p5kaCert_reach2 : (p5kaCert.allCorners.all fun u => p5kaCert.allCorners.all fun w =>
    decide (dotQ (p5kaCert.dual 2) u - dotQ (p5kaCert.dual 2) w < ((p5kaCert.reach : ℚ) + 1) * p5kaCert.delta)) = true := by
  decide +kernel

theorem p5kaCert_c0_0 : p5kaCert.sepCell ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c0_1 : p5kaCert.sepCell ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c0_2 : p5kaCert.sepCell ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c0_3 : p5kaCert.sepCell ⟨0, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c0_4 : p5kaCert.sepCell ⟨0, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c0_5 : p5kaCert.sepCell ⟨0, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c0_6 : p5kaCert.sepCell ⟨0, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c0_7 : p5kaCert.sepCell ⟨0, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c0_8 : p5kaCert.sepCell ⟨0, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c0_9 : p5kaCert.sepCell ⟨0, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c0_10 : p5kaCert.sepCell ⟨0, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c0_11 : p5kaCert.sepCell ⟨0, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kaCert_row0 : p5kaCert.sepRow ⟨0, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 12 := hj
  interval_cases j
  exacts [p5kaCert_c0_0, p5kaCert_c0_1, p5kaCert_c0_2, p5kaCert_c0_3, p5kaCert_c0_4, p5kaCert_c0_5, p5kaCert_c0_6, p5kaCert_c0_7, p5kaCert_c0_8, p5kaCert_c0_9, p5kaCert_c0_10, p5kaCert_c0_11]

theorem p5kaCert_tet0 : p5kaCert.tetRow ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c1_0 : p5kaCert.sepCell ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c1_1 : p5kaCert.sepCell ⟨1, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c1_2 : p5kaCert.sepCell ⟨1, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kaCert_c1_3 : p5kaCert.sepCell ⟨1, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

end P5KA

end GoldbergRevisited
