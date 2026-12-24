module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5TetRow
public import GoldbergFurther.P5KEy

@[expose] public section

/-!
# The further nine-faced space-filler 216-135, a Dirichlet region of the group I4_132, fills space

A nine-faced Dirichlet region of a cubic space group met in the search for Koch's regions (`koch_scan.py` of the Part V study).
It is not in Goldberg's table; it may occur in Koch's dissertation (1972), which we have not seen.

**The piece**: the Dirichlet region of the point `(1/12, 1/3, 1/3)` in its orbit under the cubic space group I4_132 (no. 214; cubic cell
edge 1): 9 corners, 16 edges, 216-135 (exact).

* the tiling: the 24 points of the orbit in a primitive cell give 24 motions of the group, and the primitive lattice the
  translations; certificate `p5kfCert`, checked by the kernel in parts (the rows of the separation check are spread over
  the modules `P5KF`, `P5KFb`, ... so that each module stays small).

DICTO, with Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set

section P5KF

/-- the corners of the Dirichlet region -/
def p5kfCorners : List Q3 := [![-1/8, 3/8, 1/8], ![-1/8, 3/8, 3/8], ![0, 1/4, 13/24], ![1/8, 1/8, 1/8], ![1/8, 1/8, 3/8], ![1/8, 3/8, 1/8], ![1/8, 3/8, 5/8], ![1/4, 7/24, 1/2], ![3/8, 3/8, 3/8]]

/-- one motion of the space group for each of the 24 points of the orbit in a primitive cell -/
def p5kfMots : Fin 24 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![-3/4, 1/4, -1/4]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![-1, 0, 0]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], ![-1/4, 1/4, -1/4]⟩,
  ⟨![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]], ![-3/4, 1/4, -1/4]⟩,
  ⟨![![-1, 0, 0], ![0, 0, 1], ![0, 1, 0]], ![-1/4, -3/4, -1/4]⟩,
  ⟨![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]], ![0, 1/2, 0]⟩,
  ⟨![![0, 0, -1], ![-1, 0, 0], ![0, 1, 0]], ![0, 1/2, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![-1/4, 3/4, 3/4]⟩,
  ⟨![![0, 0, -1], ![1, 0, 0], ![0, -1, 0]], ![0, 1/2, 1/2]⟩,
  ⟨![![0, -1, 0], ![0, 0, 1], ![-1, 0, 0]], ![0, 1/2, 1/2]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![0, -1/2, 1/2]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]], ![1/4, 1/4, 1/4]⟩,
  ⟨![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]], ![1/4, -1/4, 1/4]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, 1/2, 0]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![0, 0, 1/2]⟩,
  ⟨![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]], ![-1/4, 3/4, 1/4]⟩,
  ⟨![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]], ![-1/4, 1/4, 1/4]⟩,
  ⟨![![0, 0, 1], ![-1, 0, 0], ![0, -1, 0]], ![0, 0, 1/2]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![1/4, -1/4, 3/4]⟩,
  ⟨![![0, 1, 0], ![0, 0, -1], ![-1, 0, 0]], ![0, 1, 1/2]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![3/4, 3/4, 3/4]⟩,
  ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]], ![1/4, 3/4, 3/4]⟩]

noncomputable def p5kfCert : Cert where
  corners := p5kfCorners
  m := 24
  mot := p5kfMots
  basis := ![![1, 0, 0], ![0, 1, 0], ![1/2, 1/2, 1/2]]
  reach := 1
  normals := [![1, 1, -2], ![1, 1, 2], ![1, -2, 1], ![2, -1, -1], ![1, 2, 1], ![2, 1, 1], ![1, 1, 0], ![1, -1, 0], ![1, 0, -1], ![1, 0, 1], ![0, 1, -1], ![0, 1, 1], ![1, -1, -2], ![1, 2, -1], ![1, -1, 2], ![1, -2, -1], ![2, -1, 1], ![2, 1, -1], ![1, -9, -3], ![1, 3, -9], ![9, 3, -1], ![9, 1, -3], ![9, 1, 3], ![1, 3, 9], ![9, 3, 1], ![3, -1, -9], ![1, -3, -9], ![1, 9, -3], ![3, -9, 1], ![1, -9, 3], ![3, 6, 4], ![3, 4, -6], ![6, -3, 4], ![6, -4, -3], ![4, 9, -2], ![2, -9, -4], ![4, 2, 9], ![2, 4, -9], ![9, -2, 4], ![9, 4, -2], ![9, -4, 2], ![9, 2, -4], ![4, 6, 3], ![9, -4, -2], ![9, 2, 4], ![4, 2, -9], ![2, 4, 9], ![9, -2, -4], ![9, 4, 2], ![3, -6, -4], ![2, -4, 9], ![4, -2, -9], ![6, -3, -4], ![4, -2, 9], ![2, -4, -9], ![4, -9, -2], ![2, 9, -4], ![3, -4, 6], ![2, 9, 4], ![4, -9, 2], ![6, -4, 3], ![4, 9, 2], ![2, -9, 4], ![6, 3, -4], ![4, 3, -6], ![4, 6, -3], ![6, 3, 4], ![4, 3, 6], ![3, 1, 9], ![4, -3, -6], ![9, -3, -1], ![6, 4, -3], ![3, 9, -1], ![6, 4, 3], ![1, 9, 3], ![3, -4, -6], ![3, -9, -1], ![3, 4, 6], ![3, 9, 1], ![3, 6, -4], ![3, 1, -9], ![3, -6, 4], ![3, -1, 9], ![1, -3, 9], ![4, -3, 6], ![9, -3, 1], ![4, -6, 3], ![9, -1, 3], ![4, -6, -3], ![9, -1, -3], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![3, -1, -3], ![1, -3, 3], ![3, -3, 1], ![3, 3, -1], ![1, -3, -3], ![3, -3, -1], ![1, 3, -3], ![3, 1, 3], ![3, 3, 1], ![3, 1, -3], ![1, 3, 3], ![3, -1, 3]]
  tets := [(0, 1, 2, 6), (0, 2, 4, 7), (0, 2, 7, 6), (0, 3, 4, 8), (0, 3, 5, 8), (0, 4, 7, 8), (0, 6, 7, 8)]

theorem p5kfCert_rest0 : (p5kfCert.orthoOK && p5kfCert.normalsOK && p5kfCert.detOK && p5kfCert.tetsIdxOK &&
    p5kfCert.volOK) = true := by decide +kernel

theorem p5kfCert_reach0 : (p5kfCert.allCorners.all fun u => p5kfCert.allCorners.all fun w =>
    decide (dotQ (p5kfCert.dual 0) u - dotQ (p5kfCert.dual 0) w < ((p5kfCert.reach : ℚ) + 1) * p5kfCert.delta)) = true := by
  decide +kernel

theorem p5kfCert_reach1 : (p5kfCert.allCorners.all fun u => p5kfCert.allCorners.all fun w =>
    decide (dotQ (p5kfCert.dual 1) u - dotQ (p5kfCert.dual 1) w < ((p5kfCert.reach : ℚ) + 1) * p5kfCert.delta)) = true := by
  decide +kernel

theorem p5kfCert_reach2 : (p5kfCert.allCorners.all fun u => p5kfCert.allCorners.all fun w =>
    decide (dotQ (p5kfCert.dual 2) u - dotQ (p5kfCert.dual 2) w < ((p5kfCert.reach : ℚ) + 1) * p5kfCert.delta)) = true := by
  decide +kernel

theorem p5kfCert_c0_0 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_1 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_2 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_3 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_4 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_5 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_6 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_7 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_8 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_9 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_10 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_11 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_12 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_13 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_14 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_15 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_16 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_17 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kfCert_c0_18 : p5kfCert.sepCell ⟨0, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

end P5KF

end GoldbergRevisited
