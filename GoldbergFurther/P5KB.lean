module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5TetRow

@[expose] public section

/-!
# The further nine-faced space-filler 252-38, a Dirichlet region of the group Pn-3m, fills space

A nine-faced Dirichlet region of a cubic space group met in the search for Koch's regions (`koch_scan.py` of the Part V study).
It is not in Goldberg's table; it may occur in Koch's dissertation (1972), which we have not seen.

**The piece**: the Dirichlet region of the point `(1/12, 1/3, 1/3)` in its orbit under the cubic space group Pn-3m (no. 224; cubic cell
edge 1): 11 corners, 18 edges, 252-38 (exact).

* the tiling: the 24 points of the orbit in a primitive cell give 24 motions of the group, and the primitive lattice the
  translations; certificate `p5kbCert`, checked by the kernel in parts (the rows of the separation check are spread over
  the modules `P5KB`, `P5KBb`, ... so that each module stays small).

DICTO, with Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set

section P5KB

/-- the corners of the Dirichlet region -/
def p5kbCorners : List Q3 := [![-1/4, 1/4, 1/4], ![-1/5, 2/5, 2/5], ![-1/10, 1/10, 3/10], ![-1/10, 3/10, 1/10], ![0, 0, 0], ![0, 1/4, 1/2], ![0, 1/2, 1/4], ![0, 1/2, 1/2], ![1/5, 2/5, 3/5], ![1/5, 3/5, 2/5], ![1/2, 1/2, 1/2]]

/-- one motion of the space group for each of the 24 points of the orbit in a primitive cell -/
def p5kbMots : Fin 24 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![-1/2, -1/2, 1/2]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![-1/2, 1/2, -1/2]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, -1]], ![0, 0, 1]⟩,
  ⟨![![0, -1, 0], ![0, 0, 1], ![-1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]], ![0, 1, 0]⟩,
  ⟨![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]], ![-1/2, -1/2, 1/2]⟩,
  ⟨![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]], ![-1/2, 1/2, 1/2]⟩,
  ⟨![![0, 0, 1], ![-1, 0, 0], ![0, 1, 0]], ![-1/2, 1/2, -1/2]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, -1, 0]], ![-1/2, 1/2, 1/2]⟩,
  ⟨![![-1, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![0, 0, 1]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, 1, 0]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![0, 1, 1]⟩,
  ⟨![![0, -1, 0], ![0, 0, 1], ![1, 0, 0]], ![1/2, -1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![0, 0, -1], ![-1, 0, 0]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![1/2, 1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], ![1/2, 1/2, -1/2]⟩,
  ⟨![![0, 0, 1], ![-1, 0, 0], ![0, -1, 0]], ![0, 0, 1]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![0, -1, 0], ![-1, 0, 0]], ![0, 1, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 0, 1], ![0, 1, 0]], ![1/2, -1/2, -1/2]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![1/2, 1/2, 1/2]⟩]

noncomputable def p5kbCert : Cert where
  corners := p5kbCorners
  m := 24
  mot := p5kbMots
  basis := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  reach := 1
  normals := [![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 0, -1], ![0, 1, -1], ![1, -1, 0], ![1, 0, -3], ![1, 0, 3], ![0, 1, 3], ![0, 3, 1], ![0, 3, -1], ![0, 1, -3], ![1, -3, 0], ![1, 3, 0], ![3, -1, 0], ![3, 1, 0], ![3, 0, -1], ![3, 0, 1], ![3, 2, -3], ![3, -3, 2], ![3, 2, 3], ![3, -3, -2], ![3, 3, 2], ![3, -2, -3], ![2, 3, 3], ![3, 3, -2], ![2, -3, -3], ![3, -2, 3], ![2, 3, -3], ![2, -3, 3], ![2, 1, -3], ![2, -3, 1], ![2, -3, -1], ![2, 1, 3], ![2, -1, -3], ![2, 3, 1], ![1, 2, 3], ![3, -2, 1], ![1, -2, -3], ![3, 2, -1], ![1, 3, 2], ![3, 1, -2], ![1, -3, -2], ![3, -1, 2], ![2, -1, 3], ![2, 3, -1], ![1, 3, -2], ![3, 1, 2], ![1, -3, 2], ![3, -1, -2], ![1, 2, -3], ![3, -2, -1], ![1, -2, 3], ![3, 2, 1], ![3, 5, -6], ![3, -6, 5], ![3, -6, -5], ![3, 5, 6], ![3, -5, -6], ![3, 6, 5], ![5, 3, 6], ![6, -3, 5], ![5, -3, -6], ![6, 3, -5], ![5, 6, 3], ![6, 5, -3], ![5, -6, -3], ![6, -5, 3], ![3, -5, 6], ![3, 6, -5], ![5, 6, -3], ![6, 5, 3], ![5, -6, 3], ![6, -5, -3], ![5, 3, -6], ![6, -3, -5], ![5, -3, 6], ![6, 3, 5], ![1, 0, -2], ![1, -2, 0], ![1, -2, 1], ![1, 1, -2], ![1, 0, 2], ![1, -2, -1], ![1, 1, 2], ![1, 2, 0], ![1, -1, -2], ![1, 2, 1], ![2, -1, 0], ![2, -1, 1], ![0, 1, 2], ![2, 1, 0], ![2, 1, -1], ![2, 0, -1], ![0, 2, 1], ![2, 0, 1], ![1, -1, 2], ![1, 2, -1], ![0, 2, -1], ![2, 1, 1], ![2, -1, -1], ![0, 1, -2]]
  tets := [(0, 1, 5, 8), (0, 1, 8, 7), (0, 1, 6, 9), (0, 1, 9, 7), (0, 2, 4, 10), (0, 2, 10, 8), (0, 2, 8, 5), (0, 3, 4, 10), (0, 3, 10, 9), (0, 3, 9, 6), (0, 7, 8, 10), (0, 7, 10, 9)]

theorem p5kbCert_rest0 : (p5kbCert.orthoOK && p5kbCert.normalsOK && p5kbCert.detOK && p5kbCert.tetsIdxOK &&
    p5kbCert.volOK) = true := by decide +kernel

theorem p5kbCert_reach0 : (p5kbCert.allCorners.all fun u => p5kbCert.allCorners.all fun w =>
    decide (dotQ (p5kbCert.dual 0) u - dotQ (p5kbCert.dual 0) w < ((p5kbCert.reach : ℚ) + 1) * p5kbCert.delta)) = true := by
  decide +kernel

theorem p5kbCert_reach1 : (p5kbCert.allCorners.all fun u => p5kbCert.allCorners.all fun w =>
    decide (dotQ (p5kbCert.dual 1) u - dotQ (p5kbCert.dual 1) w < ((p5kbCert.reach : ℚ) + 1) * p5kbCert.delta)) = true := by
  decide +kernel

theorem p5kbCert_reach2 : (p5kbCert.allCorners.all fun u => p5kbCert.allCorners.all fun w =>
    decide (dotQ (p5kbCert.dual 2) u - dotQ (p5kbCert.dual 2) w < ((p5kbCert.reach : ℚ) + 1) * p5kbCert.delta)) = true := by
  decide +kernel

theorem p5kbCert_c0_0 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c0_1 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c0_2 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c0_3 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c0_4 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c0_5 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c0_6 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c0_7 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c0_8 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c0_9 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c0_10 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c0_11 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c0_12 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c0_13 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c0_14 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kbCert_c0_15 : p5kbCert.sepCell ⟨0, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

end P5KB

end GoldbergRevisited
