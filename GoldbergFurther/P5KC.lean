module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5TetRow
public import GoldbergFurther.P5KBw

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space

A nine-faced Dirichlet region of a cubic space group met in the search for Koch's regions (`koch_scan.py` of the Part V study).
It is not in Goldberg's table; it may occur in Koch's dissertation (1972), which we have not seen.

**The piece**: the Dirichlet region of the point `(1/24, 7/24, 5/12)` in its orbit under the cubic space group I432 (no. 211; cubic cell
edge 1): 10 corners, 17 edges, 1125-127 (exact).

* the tiling: the 24 points of the orbit in a primitive cell give 24 motions of the group, and the primitive lattice the
  translations; certificate `p5kcCert`, checked by the kernel in parts (the rows of the separation check are spread over
  the modules `P5KC`, `P5KCb`, ... so that each module stays small).

DICTO, with Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set

section P5KC

/-- the corners of the Dirichlet region -/
def p5kcCorners : List Q3 := [![-3/20, 1/4, 7/20], ![-3/23, 8/23, 10/23], ![-3/46, 7/46, 17/46], ![0, 0, 0], ![0, 1/4, 1/2], ![0, 1/2, 1/2], ![3/23, 8/23, 13/23], ![3/23, 10/23, 8/23], ![3/20, 7/20, 1/4], ![1/2, 1/2, 1/2]]

/-- one motion of the space group for each of the 24 points of the orbit in a primitive cell -/
def p5kcMots : Fin 24 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![0, 0, -1], ![-1, 0, 0]], ![-1/2, 1/2, 1/2]⟩,
  ⟨![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]], ![-1/2, 1/2, 1/2]⟩,
  ⟨![![0, 0, 1], ![-1, 0, 0], ![0, -1, 0]], ![-1/2, 1/2, 1/2]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![0, 0, 1]⟩,
  ⟨![![-1, 0, 0], ![0, 0, 1], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, 1, 0]⟩,
  ⟨![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![0, 0, 1]⟩,
  ⟨![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![0, 1, 0]⟩,
  ⟨![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]], ![1/2, -1/2, 1/2]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![0, 0, -1], ![1, 0, 0], ![0, -1, 0]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![0, 0, 1], ![-1, 0, 0]], ![1/2, -1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], ![1/2, 1/2, -1/2]⟩,
  ⟨![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]], ![0, 0, 1]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![0, 0, -1], ![-1, 0, 0], ![0, 1, 0]], ![1, 0, 0]⟩]

set_option maxHeartbeats 4000000 in
noncomputable def p5kcCert : Cert where
  corners := p5kcCorners
  m := 24
  mot := p5kcMots
  basis := ![![-1/2, 1/2, 1/2], ![1/2, -1/2, 1/2], ![1/2, 1/2, -1/2]]
  reach := 1
  normals := [![0, 3, -5], ![3, 5, 0], ![5, 0, 3], ![0, 3, 5], ![5, 0, -3], ![3, -5, 0], ![5, 3, 0], ![0, 5, -3], ![0, 5, 3], ![5, -3, 0], ![3, 0, -5], ![3, 0, 5], ![3, 2, -3], ![2, -3, 3], ![3, 3, 2], ![2, 3, -3], ![3, -2, 3], ![2, 3, 3], ![3, -2, -3], ![3, 3, -2], ![2, -3, -3], ![3, 2, 3], ![3, -3, -2], ![3, -3, 2], ![1, -2, 1], ![1, 1, -2], ![2, 1, 1], ![1, 2, -1], ![2, 1, -1], ![1, 2, 1], ![1, -1, 2], ![1, -1, -2], ![1, 1, 2], ![1, -2, -1], ![2, -1, -1], ![2, -1, 1], ![3, 0, -13], ![0, 13, -3], ![13, 0, -3], ![13, 3, 0], ![3, 13, 0], ![3, 0, 13], ![3, -13, 0], ![13, 0, 3], ![0, 13, 3], ![0, 3, -13], ![0, 3, 13], ![13, -3, 0], ![15, 23, -30], ![23, 30, -15], ![30, 23, -15], ![30, 15, 23], ![15, -23, -30], ![15, 30, -23], ![15, 23, 30], ![15, -30, -23], ![15, 30, 23], ![30, 23, 15], ![30, -23, -15], ![30, 15, -23], ![23, 30, 15], ![23, -30, -15], ![23, 15, -30], ![23, -15, 30], ![23, -15, -30], ![23, 15, 30], ![23, -30, 15], ![30, -15, -23], ![30, -23, 15], ![15, -30, 23], ![15, -23, 30], ![30, -15, 23], ![1, -5, 4], ![5, 4, 1], ![4, 5, 1], ![4, -1, 5], ![1, 5, 4], ![1, -4, 5], ![1, -5, -4], ![1, 4, 5], ![1, -4, -5], ![4, 5, -1], ![4, -5, 1], ![4, -1, -5], ![5, 4, -1], ![5, -4, 1], ![5, -1, -4], ![5, 1, 4], ![5, 1, -4], ![5, -1, 4], ![5, -4, -1], ![4, 1, -5], ![4, -5, -1], ![1, 4, -5], ![1, 5, -4], ![4, 1, 5], ![12, 3, -17], ![9, 5, -14], ![6, -15, -1], ![4, -11, 1], ![13, -20, -23], ![3, 17, -12], ![5, 14, -9], ![15, -1, 6], ![11, 1, 4], ![20, -23, 13], ![17, 3, -12], ![14, 5, -9], ![1, -15, -6], ![1, 11, 4], ![23, -20, -13], ![17, 12, 3], ![14, 9, 5], ![1, 6, -15], ![1, -4, 11], ![23, 13, -20], ![12, -3, -17], ![9, -5, -14], ![6, 15, -1], ![4, 11, 1], ![13, 20, -23], ![12, 17, -3], ![9, 14, -5], ![6, 1, 15], ![4, -1, 11], ![13, 23, 20], ![12, 3, 17], ![9, 5, 14], ![6, -15, 1], ![4, -11, -1], ![13, -20, 23], ![12, -17, -3], ![9, -14, -5], ![6, -1, 15], ![4, 1, 11], ![13, -23, 20], ![12, 17, 3], ![9, 14, 5], ![6, 1, -15], ![4, -1, -11], ![13, 23, -20], ![17, 3, 12], ![14, 5, 9], ![1, -15, 6], ![1, 11, -4], ![23, -20, 13], ![17, -3, -12], ![14, -5, -9], ![1, 15, -6], ![1, -11, 4], ![23, 20, -13], ![17, 12, -3], ![14, 9, -5], ![1, 6, 15], ![1, -4, -11], ![23, 13, 20], ![3, 17, 12], ![5, 14, 9], ![15, -1, -6], ![11, 1, -4], ![20, -23, -13], ![3, -17, -12], ![5, -14, -9], ![15, 1, 6], ![11, -1, 4], ![20, 23, 13], ![3, 12, -17], ![5, 9, -14], ![15, -6, 1], ![11, -4, -1], ![20, -13, 23], ![3, -12, 17], ![5, -9, 14], ![15, 6, -1], ![11, 4, 1], ![20, 13, -23], ![3, -12, -17], ![5, -9, -14], ![15, 6, 1], ![11, 4, -1], ![20, 13, 23], ![3, 12, 17], ![5, 9, 14], ![15, -6, -1], ![11, -4, 1], ![20, -13, -23], ![3, -17, 12], ![5, -14, 9], ![15, 1, -6], ![11, -1, -4], ![20, 23, -13], ![17, -12, -3], ![14, -9, -5], ![1, -6, 15], ![1, 4, -11], ![23, -13, 20], ![17, -3, 12], ![14, -5, 9], ![1, 15, 6], ![1, -11, -4], ![23, 20, 13], ![12, -17, 3], ![9, -14, 5], ![6, -1, -15], ![4, 1, -11], ![13, -23, -20], ![12, -3, 17], ![9, -5, 14], ![6, 15, 1], ![4, 11, -1], ![13, 20, 23], ![17, -12, 3], ![14, -9, 5], ![1, -6, -15], ![1, 4, 11], ![23, -13, -20], ![0, 3, 7], ![0, 7, -3], ![3, -7, 0], ![7, 3, 0], ![3, 7, 0], ![7, -3, 0], ![3, 0, 7], ![7, 0, -3], ![0, 3, -7], ![0, 7, 3], ![7, 0, 3], ![3, 0, -7], ![6, 5, -1], ![1, 0, -2], ![1, 6, -5], ![5, 1, -6], ![0, 2, -1], ![1, 5, -6], ![5, 6, -1], ![2, 0, -1], ![1, 6, 5], ![5, 1, 6], ![2, 1, 0], ![1, -6, -5], ![6, -5, -1], ![1, 2, 0], ![6, 1, -5], ![1, 0, 2], ![6, 5, 1], ![6, -1, -5], ![1, -2, 0], ![1, -5, -6], ![6, 1, 5], ![1, 5, 6], ![2, 0, 1], ![5, 6, 1], ![5, -6, -1], ![0, 2, 1], ![5, -1, -6], ![0, 1, -2], ![6, -1, 5], ![5, -6, 1], ![0, 1, 2], ![5, -1, 6], ![6, -5, 1], ![2, -1, 0], ![1, -5, 6], ![1, -6, 5]]
  tets := [(0, 1, 4, 6), (0, 1, 6, 5), (0, 2, 3, 9), (0, 2, 9, 6), (0, 2, 6, 4), (0, 3, 8, 9), (0, 5, 6, 9), (0, 5, 7, 9), (0, 7, 8, 9)]

theorem p5kcCert_rest0 : (p5kcCert.orthoOK && p5kcCert.normalsOK && p5kcCert.detOK && p5kcCert.tetsIdxOK &&
    p5kcCert.volOK) = true := by decide +kernel

theorem p5kcCert_reach0 : (p5kcCert.allCorners.all fun u => p5kcCert.allCorners.all fun w =>
    decide (dotQ (p5kcCert.dual 0) u - dotQ (p5kcCert.dual 0) w < ((p5kcCert.reach : ℚ) + 1) * p5kcCert.delta)) = true := by
  decide +kernel

theorem p5kcCert_reach1 : (p5kcCert.allCorners.all fun u => p5kcCert.allCorners.all fun w =>
    decide (dotQ (p5kcCert.dual 1) u - dotQ (p5kcCert.dual 1) w < ((p5kcCert.reach : ℚ) + 1) * p5kcCert.delta)) = true := by
  decide +kernel

theorem p5kcCert_reach2 : (p5kcCert.allCorners.all fun u => p5kcCert.allCorners.all fun w =>
    decide (dotQ (p5kcCert.dual 2) u - dotQ (p5kcCert.dual 2) w < ((p5kcCert.reach : ℚ) + 1) * p5kcCert.delta)) = true := by
  decide +kernel

theorem p5kcCert_c0_0 : p5kcCert.sepCell ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c0_1 : p5kcCert.sepCell ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c0_2 : p5kcCert.sepCell ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c0_3 : p5kcCert.sepCell ⟨0, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c0_4 : p5kcCert.sepCell ⟨0, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c0_5 : p5kcCert.sepCell ⟨0, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

end P5KC

end GoldbergRevisited
