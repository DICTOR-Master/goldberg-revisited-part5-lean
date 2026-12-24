module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5TetRow
public import GoldbergFurther.P5KCzzd

@[expose] public section

/-!
# The further nine-faced space-filler 36-143, a Dirichlet region of the group I-43d, fills space

A nine-faced Dirichlet region of a cubic space group met in the search for Koch's regions (`koch_scan.py` of the Part V study).
It is not in Goldberg's table; it may occur in Koch's dissertation (1972), which we have not seen.

**The piece**: the Dirichlet region of the point `(0, 0, 1/8)` in its orbit under the cubic space group I-43d (no. 220; cubic cell
edge 1): 8 corners, 15 edges, 36-143 (exact).

* the tiling: the 24 points of the orbit in a primitive cell give 24 motions of the group, and the primitive lattice the
  translations; certificate `p5kdCert`, checked by the kernel in parts (the rows of the separation check are spread over
  the modules `P5KD`, `P5KDb`, ... so that each module stays small).

DICTO, with Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set

section P5KD

/-- the corners of the Dirichlet region -/
def p5kdCorners : List Q3 := [![-1/4, 0, 0], ![-1/8, 0, 1/4], ![-1/12, -1/12, -1/12], ![0, -1/4, 0], ![0, -1/4, 1/4], ![0, 1/4, 1/4], ![1/6, 1/6, 1/6], ![1/4, 0, 1/4]]

/-- one motion of the space group for each of the 24 points of the orbit in a primitive cell -/
def p5kdMots : Fin 24 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, 1]], ![-3/4, -1/4, -1/4]⟩,
  ⟨![![0, 0, -1], ![1, 0, 0], ![0, -1, 0]], ![-1/2, 0, 0]⟩,
  ⟨![![0, 1, 0], ![0, 0, -1], ![-1, 0, 0]], ![-1/2, -1/2, 0]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![-1/2, -1/2, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![-1/2, 0, 0]⟩,
  ⟨![![0, -1, 0], ![0, 0, 1], ![-1, 0, 0]], ![-1/2, 0, 0]⟩,
  ⟨![![0, 0, 1], ![-1, 0, 0], ![0, -1, 0]], ![-1/2, -1/2, 0]⟩,
  ⟨![![0, 0, -1], ![0, 1, 0], ![-1, 0, 0]], ![-1/4, -1/4, 1/4]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![1, 0, 0]], ![-1/4, 1/4, 1/4]⟩,
  ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]], ![-1/4, -1/4, -1/4]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, -1]], ![-1/4, -1/4, 1/4]⟩,
  ⟨![![-1, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![-1/4, -1/4, 1/4]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![-1/4, 1/4, 1/4]⟩,
  ⟨![![0, 0, -1], ![-1, 0, 0], ![0, 1, 0]], ![0, -1/2, 0]⟩,
  ⟨![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]], ![0, -1/2, 0]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, -1/2, 0]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![1/4, -1/4, 1/4]⟩,
  ⟨![![0, 1, 0], ![-1, 0, 0], ![0, 0, -1]], ![1/4, -1/4, 1/4]⟩,
  ⟨![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]], ![1/4, 1/4, 1/4]⟩,
  ⟨![![0, 0, 1], ![0, -1, 0], ![-1, 0, 0]], ![1/4, -1/4, 1/4]⟩,
  ⟨![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]], ![1/4, 1/4, 1/4]⟩]

noncomputable def p5kdCert : Cert where
  corners := p5kdCorners
  m := 24
  mot := p5kdMots
  basis := ![![1, 0, 0], ![0, 1, 0], ![1/2, 1/2, 1/2]]
  reach := 1
  normals := [![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![2, 1, -1], ![1, -2, -1], ![1, 2, -1], ![1, 1, -2], ![2, -1, 1], ![1, 1, 2], ![2, -1, -1], ![1, 2, 1], ![1, -1, 2], ![2, 1, 1], ![1, -1, -2], ![1, -2, 1], ![1, 4, -2], ![2, -1, -4], ![4, 1, 2], ![1, -2, -4], ![2, 1, -4], ![4, 2, 1], ![4, 2, -1], ![1, -4, 2], ![2, 1, 4], ![1, -4, -2], ![2, 4, -1], ![4, -1, -2], ![2, -4, 1], ![4, 1, -2], ![1, -2, 4], ![1, 2, 4], ![2, -1, 4], ![4, -2, -1], ![1, 4, 2], ![4, -2, 1], ![1, 2, -4], ![2, 4, 1], ![4, -1, 2], ![2, -4, -1], ![0, 1, -1], ![1, 1, 0], ![1, 0, -1], ![1, -1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]]
  tets := [(0, 1, 4, 7), (0, 1, 7, 5), (0, 2, 3, 7), (0, 2, 7, 6), (0, 3, 4, 7), (0, 5, 6, 7)]

theorem p5kdCert_rest0 : (p5kdCert.orthoOK && p5kdCert.normalsOK && p5kdCert.detOK && p5kdCert.tetsIdxOK &&
    p5kdCert.volOK) = true := by decide +kernel

theorem p5kdCert_reach0 : (p5kdCert.allCorners.all fun u => p5kdCert.allCorners.all fun w =>
    decide (dotQ (p5kdCert.dual 0) u - dotQ (p5kdCert.dual 0) w < ((p5kdCert.reach : ℚ) + 1) * p5kdCert.delta)) = true := by
  decide +kernel

theorem p5kdCert_reach1 : (p5kdCert.allCorners.all fun u => p5kdCert.allCorners.all fun w =>
    decide (dotQ (p5kdCert.dual 1) u - dotQ (p5kdCert.dual 1) w < ((p5kdCert.reach : ℚ) + 1) * p5kdCert.delta)) = true := by
  decide +kernel

theorem p5kdCert_reach2 : (p5kdCert.allCorners.all fun u => p5kdCert.allCorners.all fun w =>
    decide (dotQ (p5kdCert.dual 2) u - dotQ (p5kdCert.dual 2) w < ((p5kdCert.reach : ℚ) + 1) * p5kdCert.delta)) = true := by
  decide +kernel

theorem p5kdCert_c0_0 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_1 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_2 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_3 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_4 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_5 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_6 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_7 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_8 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_9 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_10 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_11 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_12 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_13 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_14 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_15 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_16 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_17 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_18 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_19 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_20 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_21 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨21, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_22 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨22, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c0_23 : p5kdCert.sepCell ⟨0, by decide⟩ ⟨23, by decide⟩ = true := by decide +kernel

theorem p5kdCert_row0 : p5kdCert.sepRow ⟨0, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 24 := hj
  interval_cases j
  exacts [p5kdCert_c0_0, p5kdCert_c0_1, p5kdCert_c0_2, p5kdCert_c0_3, p5kdCert_c0_4, p5kdCert_c0_5, p5kdCert_c0_6, p5kdCert_c0_7, p5kdCert_c0_8, p5kdCert_c0_9, p5kdCert_c0_10, p5kdCert_c0_11, p5kdCert_c0_12, p5kdCert_c0_13, p5kdCert_c0_14, p5kdCert_c0_15, p5kdCert_c0_16, p5kdCert_c0_17, p5kdCert_c0_18, p5kdCert_c0_19, p5kdCert_c0_20, p5kdCert_c0_21, p5kdCert_c0_22, p5kdCert_c0_23]

theorem p5kdCert_tet0 : p5kdCert.tetRow ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_0 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_1 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_2 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_3 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_4 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_5 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_6 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_7 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_8 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_9 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_10 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨10, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_11 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨11, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_12 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨12, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_13 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨13, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_14 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨14, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_15 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨15, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_16 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_17 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨17, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_18 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨18, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_19 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨19, by decide⟩ = true := by decide +kernel

theorem p5kdCert_c1_20 : p5kdCert.sepCell ⟨1, by decide⟩ ⟨20, by decide⟩ = true := by decide +kernel

end P5KD

end GoldbergRevisited
