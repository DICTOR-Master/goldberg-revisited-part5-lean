module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5Cell13z  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 9-XXI and 9-XXI-1 (joins of pinwheel eighths of square prisms) fill space

M. Goldberg, "On the space-filling enneahedra", Geom. Dedicata 12 (1982), Section 3: "A square prism can be divided into eight
congruent parts, shown as 7-XXVII or 7-XXVII-1 ... A collection of square prisms divided into these two ways can be arranged in a layer
in a checkerboard pattern so that the parts of one set meet face-to-face with the parts of the adjacent sets which are mirror images
of them. If each part is joined with its mating mirror image, then new space-fillers of nine faces are produced. They are designated
as 9-XXI and 9-XXI-1" (table: 135-54 and 270-2(10)).

**The pieces** (one member each, pinwheel parameter `1/4`): Part III's eighth `pin (1/4) g` of the prism `[-1,1]² × [-1-g, 1+g]`
(`Hepta7XXVII.lean`) joined with its mirror image in the side `x = 1`; `g = 0` gives 9-XXI, `g = 1/2` gives 9-XXI-1.

* the tilings: the 8 symmetries of the central prism about its axis carry the join onto the joins of all 8 eighths of the prism (they
  keep the checkerboard), with the lattice `(2,-2,0)`, `(2,2,0)`, `(0,0,2+2g)`; certificates `p5j0Cert`, `p5j1Cert` checked by
  `decide +kernel` (generated and checked exactly by `scripts/gen_p5_join.py` of the Part V study).
-/

namespace GoldbergRevisited

open Set

section P5Join

/-- the corners of 9-XXI (one member) -/
def p5j0Corners : List Q3 := [![0, 0, -1], ![0, 0, 0], ![1/2, 1, -1], ![1, -1/2, -1], ![1, 1/2, 1], ![1, 1, 0], ![3/2, 1, -1], ![2, 0, -1], ![2, 0, 0]]

def p5j0Mots : Fin 8 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![0, 0, 0]⟩]

def p5j0Cert : Cert where
  corners := p5j0Corners
  m := 8
  mot := p5j0Mots
  basis := ![![2, -2, 0], ![2, 2, 0], ![0, 0, 2]]
  reach := 1
  normals := [![2, -1, 0], ![1, 2, 0], ![0, 0, 1], ![0, 1, 0], ![1, 0, 0], ![1, -1, 0], ![1, 1, 0], ![1, -2, 0], ![2, 1, 0], ![3, -2, -1], ![2, -3, 1], ![2, 3, -1], ![3, 2, 1], ![3, -2, 1], ![2, -3, -1], ![2, 3, 1], ![3, 2, -1], ![2, -2, -1], ![2, 2, 1], ![2, 2, -1], ![2, -2, 1], ![2, -3, -4], ![3, 2, -4], ![2, -3, 4], ![3, 2, 4], ![0, 2, -1], ![2, 0, 1], ![0, 2, 1], ![2, 0, -1], ![2, -1, -1], ![1, 2, -2], ![1, 6, -2], ![8, -12, -1], ![1, 2, -1], ![2, -1, 2], ![6, -1, 2], ![12, 8, -1], ![2, -1, 1], ![1, 2, 2], ![1, 6, 2], ![8, -12, 1], ![1, 2, 1], ![2, -1, -2], ![6, -1, -2], ![12, 8, 1], ![2, 1, 1], ![1, -2, 2], ![1, -6, 2], ![8, 12, 1], ![2, 3, 4], ![1, -2, -1], ![2, 1, 2], ![6, 1, 2], ![12, -8, -1], ![3, -2, -4], ![2, 1, -1], ![1, -2, -2], ![1, -6, -2], ![8, 12, -1], ![2, 3, -4], ![1, -2, 1], ![2, 1, -2], ![6, 1, -2], ![12, -8, 1], ![3, -2, 4]]
  tets := [(0, 1, 2, 5), (0, 1, 5, 4), (0, 1, 3, 8), (0, 1, 8, 4), (0, 2, 5, 6), (0, 3, 7, 8), (0, 4, 5, 6), (0, 4, 6, 8), (0, 6, 7, 8)]

theorem p5j0Cert_check : p5j0Cert.check = true := by decide +kernel

/-- **Goldberg's 9-XXI** (one member: Part III's `pin (1/4) 0` joined with its mirror image in `x = 1`; 135-54) -/
def goldberg9XXI : Set Space := convexHull ℝ {!₂[0, 0, (-1)], !₂[0, 0, 0], !₂[(1/2), 1, (-1)], !₂[1, (-1/2), (-1)], !₂[1, (1/2), 1], !₂[1, 1, 0], !₂[(3/2), 1, (-1)], !₂[2, 0, (-1)], !₂[2, 0, 0]}

theorem p5j0Cert_piece : p5j0Cert.piece = goldberg9XXI := by
  rw [Cert.piece, hullL, goldberg9XXI]
  congr 1
  simp only [p5j0Cert, p5j0Corners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **9-XXI fills space** -/
theorem goldberg9XXI_fillsSpace : FillsSpace goldberg9XXI := p5j0Cert_piece ▸ Cert.fillsSpace p5j0Cert_check

/-- the corners of 9-XXI-1 (one member) -/
def p5j1Corners : List Q3 := [![0, 0, -3/2], ![0, 0, 0], ![1/2, 1, -3/2], ![1/2, 1, -1], ![1, -1/2, -3/2], ![1, -1/2, -1], ![1, 1/2, 1], ![1, 1, 0], ![3/2, 1, -3/2], ![3/2, 1, -1], ![2, 0, -3/2], ![2, 0, 0]]

def p5j1Mots : Fin 8 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![0, 0, 0]⟩]

def p5j1Cert : Cert where
  corners := p5j1Corners
  m := 8
  mot := p5j1Mots
  basis := ![![2, -2, 0], ![2, 2, 0], ![0, 0, 3]]
  reach := 1
  normals := [![2, -1, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![1, -1, 0], ![6, -5, -8], ![6, -5, 8], ![5, 6, -8], ![5, 6, 8], ![1, 2, 0], ![1, -2, 0], ![2, 1, 0], ![2, 3, 0], ![3, -2, 0], ![2, -3, 0], ![3, 2, 0], ![6, -3, -2], ![3, 6, -2], ![6, -3, 2], ![3, 6, 2], ![6, 5, 8], ![5, -6, -8], ![6, 5, -8], ![5, -6, 8], ![2, -2, -1], ![2, 2, 1], ![2, 2, -1], ![2, -2, 1], ![7, -4, -2], ![4, -7, 2], ![4, 7, -2], ![7, 4, 2], ![7, -4, 2], ![4, -7, -2], ![4, 7, 2], ![7, 4, -2], ![6, 3, 2], ![3, -6, -2], ![6, 3, -2], ![3, -6, 2], ![0, 2, -1], ![2, 0, 1], ![0, 2, 1], ![2, 0, -1], ![4, -1, -2], ![3, 2, -4], ![3, 14, -4], ![2, -1, -4], ![3, 6, -4], ![9, -13, -1], ![6, -9, -8], ![1, 4, -2], ![2, -3, 4], ![14, -3, 4], ![1, 2, -4], ![6, -3, 4], ![13, 9, -1], ![9, 6, -8], ![4, -1, 2], ![3, 2, 4], ![3, 14, 4], ![2, -1, 4], ![3, 6, 4], ![9, -13, 1], ![6, -9, 8], ![1, 4, 2], ![2, -3, -4], ![14, -3, -4], ![1, 2, 4], ![6, -3, -4], ![13, 9, 1], ![9, 6, 8], ![4, 1, 2], ![3, -2, 4], ![3, -14, 4], ![2, 1, 4], ![3, -6, 4], ![9, 13, 1], ![6, 9, 8], ![1, -4, -2], ![2, 3, 4], ![14, 3, 4], ![1, -2, -4], ![6, 3, 4], ![13, -9, -1], ![9, -6, -8], ![4, 1, -2], ![3, -2, -4], ![3, -14, -4], ![2, 1, -4], ![3, -6, -4], ![9, 13, -1], ![6, 9, -8], ![1, -4, 2], ![2, 3, -4], ![14, 3, -4], ![1, -2, 4], ![6, 3, -4], ![13, -9, 1], ![9, -6, 8]]
  tets := [(0, 1, 3, 7), (0, 1, 7, 6), (0, 1, 5, 11), (0, 1, 11, 6), (0, 2, 3, 7), (0, 2, 7, 9), (0, 2, 9, 8), (0, 4, 5, 11), (0, 4, 11, 10), (0, 6, 7, 9), (0, 6, 9, 11), (0, 8, 9, 11), (0, 8, 11, 10)]

theorem p5j1Cert_check : p5j1Cert.check = true := by decide +kernel

/-- **Goldberg's 9-XXI-1** (one member: Part III's `pin (1/4) 1/2` joined with its mirror image in `x = 1`; 270-2(10)) -/
def goldberg9XXI1 : Set Space := convexHull ℝ {!₂[0, 0, (-3/2)], !₂[0, 0, 0], !₂[(1/2), 1, (-3/2)], !₂[(1/2), 1, (-1)], !₂[1, (-1/2), (-3/2)], !₂[1, (-1/2), (-1)], !₂[1, (1/2), 1], !₂[1, 1, 0], !₂[(3/2), 1, (-3/2)], !₂[(3/2), 1, (-1)], !₂[2, 0, (-3/2)], !₂[2, 0, 0]}

theorem p5j1Cert_piece : p5j1Cert.piece = goldberg9XXI1 := by
  rw [Cert.piece, hullL, goldberg9XXI1]
  congr 1
  simp only [p5j1Cert, p5j1Corners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **9-XXI-1 fills space** -/
theorem goldberg9XXI1_fillsSpace : FillsSpace goldberg9XXI1 := p5j1Cert_piece ▸ Cert.fillsSpace p5j1Cert_check

/-- the corners of the eleven-faced union of four eighths `pin (1/4) 0` (two of each hand) -/
def p5u0Corners : List Q3 := [![0, 0, -2], ![0, 0, 0], ![1/2, 1, -1], ![1, -1/2, -1], ![1, 1/2, -3], ![1, 1/2, 1], ![1, 1, -2], ![1, 1, 0], ![3/2, 1, -1], ![2, 0, -2], ![2, 0, 0]]

def p5u0Cert : Cert where
  corners := p5u0Corners
  m := 8
  mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![0, 0, 0]⟩]
  basis := ![![2, -2, 0], ![2, 2, 0], ![0, 0, 4]]
  reach := 1
  normals := [![2, -1, 0], ![0, 1, 0], ![0, 1, -1], ![0, 1, 1], ![2, 1, 0], ![1, 0, -1], ![1, 0, 1], ![1, 0, 0], ![1, 2, 0], ![2, -2, 1], ![2, -2, -1], ![1, -2, 0], ![2, 2, -1], ![2, 2, 1], ![1, -1, 0], ![1, 1, 0], ![0, 2, 1], ![0, 2, -1], ![2, 0, -1], ![2, 0, 1], ![4, -2, -1], ![2, -4, 1], ![2, 4, -1], ![4, 2, 1], ![4, -2, 1], ![2, -4, -1], ![2, 4, 1], ![4, 2, -1], ![1, 4, -1], ![6, -10, 1], ![10, -14, -1], ![2, -1, -2], ![4, -1, 1], ![10, 6, 1], ![14, 10, -1], ![1, 2, -2], ![1, 4, 1], ![6, -10, -1], ![10, -14, 1], ![2, -1, 2], ![4, -1, -1], ![10, 6, -1], ![14, 10, 1], ![1, 2, 2], ![1, -4, 1], ![6, 10, -1], ![10, 14, 1], ![2, 1, 2], ![4, 1, 1], ![10, -6, 1], ![14, -10, -1], ![1, -2, -2], ![1, -4, -1], ![6, 10, 1], ![10, 14, -1], ![2, 1, -2], ![4, 1, -1], ![10, -6, -1], ![14, -10, 1], ![1, -2, 2]]
  tets := [(0, 1, 2, 7), (0, 1, 7, 5), (0, 1, 3, 10), (0, 1, 10, 5), (0, 2, 6, 8), (0, 2, 8, 7), (0, 3, 9, 10), (0, 4, 6, 8), (0, 4, 8, 9), (0, 5, 7, 8), (0, 5, 8, 10), (0, 8, 9, 10)]

theorem p5u0Cert_check : p5u0Cert.check = true := by decide +kernel

/-- the union of four eighths `pin (1/4) 0`: the eighth, its mirror image in `x = 1`, and the mirror images of both in the base
plane `z = (-1)` (74-74) -/
def p5union0 : Set Space := convexHull ℝ {!₂[0, 0, (-2)], !₂[0, 0, 0], !₂[(1/2), 1, (-1)], !₂[1, (-1/2), (-1)], !₂[1, (1/2), (-3)], !₂[1, (1/2), 1], !₂[1, 1, (-2)], !₂[1, 1, 0], !₂[(3/2), 1, (-1)], !₂[2, 0, (-2)], !₂[2, 0, 0]}

theorem p5u0Cert_piece : p5u0Cert.piece = p5union0 := by
  rw [Cert.piece, hullL, p5union0]
  congr 1
  simp only [p5u0Cert, p5u0Corners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

theorem p5union0_fillsSpace : FillsSpace p5union0 := p5u0Cert_piece ▸ Cert.fillsSpace p5u0Cert_check

/-- the half-turn about the line through the centroid in the direction `y` -/
def p5u0M : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]]
theorem p5u0M_ortho : OrthoR p5u0M := by simp only [OrthoR, p5u0M]; norm_num
noncomputable def p5u0S : Space ≃ᵃⁱ[ℝ] Space := isoR p5u0M p5u0M_ortho !₂[2, 0, (-2)]
theorem p5u0S_apply (z : Space) : p5u0S z = !₂[2 - z 0, z 1, (-2) - z 2] := by
  ext i; fin_cases i <;> simp [p5u0S, isoR_coord, p5u0M] <;> ring
theorem p5u0S_invol (z : Space) : p5u0S (p5u0S z) = z := by
  rw [p5u0S_apply, p5u0S_apply]; ext i; fin_cases i <;> simp

set_option maxHeartbeats 4000000 in
theorem p5u0S_sub : p5u0S '' p5union0 ⊆ p5union0 := by
  rw [p5union0, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p5u0S_apply] <;> norm_num

/-- **Goldberg's 9-XXII**: the half of the eleven-faced union by the plane through its 2-fold axis with normal `!₂[2, 0, (-1)]` (153-46) -/
def goldberg9XXII : Set Space := p5union0 ∩ {z | inner ℝ (!₂[2, 0, (-1)] : Space) z ≤ 3}

/-- **9-XXII fills space** -/
theorem goldberg9XXII_fillsSpace : FillsSpace goldberg9XXII :=
  fillsSpace_half p5union0_fillsSpace (by rw [p5union0]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (by rw [p5union0]; exact convex_convexHull ℝ _) p5u0S
    (image_eq_of_invol p5u0S_invol p5u0S_sub) p5u0S_invol (ne_zero_of_coord 0 (by simp)) 3
    (fun z => by rw [p5u0S_apply]; simp [inner3] <;> ring)

/-- **Goldberg's 10-XXIII**: the half of the eleven-faced union by the plane through its 2-fold axis with normal `!₂[1, 0, (-2)]`
(10144-48) -/
def goldberg10XXIII : Set Space := p5union0 ∩ {z | inner ℝ (!₂[1, 0, (-2)] : Space) z ≤ 3}

/-- **10-XXIII fills space** -/
theorem goldberg10XXIII_fillsSpace : FillsSpace goldberg10XXIII :=
  fillsSpace_half p5union0_fillsSpace (by rw [p5union0]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (by rw [p5union0]; exact convex_convexHull ℝ _) p5u0S
    (image_eq_of_invol p5u0S_invol p5u0S_sub) p5u0S_invol (ne_zero_of_coord 0 (by simp)) 3
    (fun z => by rw [p5u0S_apply]; simp [inner3] <;> ring)

/-- **Goldberg's 8-XXXIX**: the half of the eleven-faced union by the plane through its 2-fold axis with normal `!₂[1, 0, (-1)]`
(143-36) -/
def goldberg8XXXIX : Set Space := p5union0 ∩ {z | inner ℝ (!₂[1, 0, (-1)] : Space) z ≤ 2}

/-- **8-XXXIX fills space** -/
theorem goldberg8XXXIX_fillsSpace : FillsSpace goldberg8XXXIX :=
  fillsSpace_half p5union0_fillsSpace (by rw [p5union0]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (by rw [p5union0]; exact convex_convexHull ℝ _) p5u0S
    (image_eq_of_invol p5u0S_invol p5u0S_sub) p5u0S_invol (ne_zero_of_coord 0 (by simp)) 2
    (fun z => by rw [p5u0S_apply]; simp [inner3] <;> ring)

/-- the corners of the eleven-faced union of four eighths `pin (1/4) 1/2` (two of each hand) -/
def p5u1Corners : List Q3 := [![0, 0, -3], ![0, 0, 0], ![1/2, 1, -2], ![1/2, 1, -1], ![1, -1/2, -2], ![1, -1/2, -1], ![1, 1/2, -4], ![1, 1/2, 1], ![1, 1, -3], ![1, 1, 0], ![3/2, 1, -2], ![3/2, 1, -1], ![2, 0, -3], ![2, 0, 0]]

def p5u1Cert : Cert where
  corners := p5u1Corners
  m := 8
  mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![0, 0, 0]⟩]
  basis := ![![2, -2, 0], ![2, 2, 0], ![0, 0, 6]]
  reach := 1
  normals := [![2, -1, 0], ![0, 1, 0], ![1, 0, 1], ![2, 0, -1], ![1, 0, 0], ![1, 1, 0], ![1, 0, -1], ![1, -1, 0], ![2, 0, 1], ![2, -3, 0], ![2, 3, 0], ![1, 6, -4], ![1, 6, 4], ![2, -2, 1], ![2, -2, -1], ![2, 2, -1], ![2, 2, 1], ![2, 1, 0], ![1, 2, 0], ![1, -2, 0], ![0, 1, -1], ![0, 1, 1], ![6, -1, -4], ![6, -1, 4], ![0, 2, 1], ![0, 2, -1], ![1, -2, 1], ![1, -2, -1], ![2, 1, -1], ![2, 1, 1], ![5, -2, -1], ![5, 2, 1], ![5, -2, 1], ![5, 2, -1], ![2, -5, 1], ![3, 2, -2], ![2, 5, -1], ![2, -3, 2], ![2, -5, -1], ![3, 2, 2], ![2, 5, 1], ![2, -3, -2], ![3, -2, -2], ![2, 3, -2], ![3, 2, 0], ![3, -2, 2], ![2, 3, 2], ![2, -1, 1], ![1, 2, 1], ![3, -2, 0], ![2, -1, -1], ![1, 2, -1], ![3, 10, -2], ![4, -1, -1], ![2, 1, -2], ![6, -10, 1], ![12, -16, -1], ![6, -5, -4], ![10, -3, 2], ![1, 4, -1], ![1, -2, 2], ![10, 6, 1], ![16, 12, -1], ![5, 6, -4], ![3, 10, 2], ![4, -1, 1], ![2, 1, 2], ![6, -10, -1], ![12, -16, 1], ![6, -5, 4], ![10, -3, -2], ![1, 4, 1], ![1, -2, -2], ![10, 6, -1], ![16, 12, 1], ![5, 6, 4], ![3, -10, 2], ![4, 1, 1], ![2, -1, 2], ![6, 10, -1], ![12, 16, 1], ![6, 1, 4], ![6, 5, 4], ![10, 3, 2], ![1, -4, -1], ![1, 2, 2], ![10, -6, 1], ![16, -12, -1], ![1, -6, -4], ![5, -6, -4], ![3, -10, -2], ![4, 1, -1], ![2, -1, -2], ![6, 10, 1], ![12, 16, -1], ![6, 1, -4], ![6, 5, -4], ![10, 3, -2], ![1, -4, 1], ![1, 2, -2], ![10, -6, -1], ![16, -12, 1], ![1, -6, 4], ![5, -6, 4]]
  tets := [(0, 1, 3, 9), (0, 1, 9, 7), (0, 1, 5, 13), (0, 1, 13, 7), (0, 2, 3, 9), (0, 2, 9, 11), (0, 2, 11, 10), (0, 2, 10, 8), (0, 4, 5, 13), (0, 4, 13, 12), (0, 6, 8, 10), (0, 6, 10, 12), (0, 7, 9, 11), (0, 7, 11, 13), (0, 10, 11, 13), (0, 10, 13, 12)]

theorem p5u1Cert_check : p5u1Cert.check = true := by decide +kernel

/-- the union of four eighths `pin (1/4) 1/2`: the eighth, its mirror image in `x = 1`, and the mirror images of both in the base
plane `z = (-3/2)` (10(10)0-4(10)) -/
def p5union1 : Set Space := convexHull ℝ {!₂[0, 0, (-3)], !₂[0, 0, 0], !₂[(1/2), 1, (-2)], !₂[(1/2), 1, (-1)], !₂[1, (-1/2), (-2)], !₂[1, (-1/2), (-1)], !₂[1, (1/2), (-4)], !₂[1, (1/2), 1], !₂[1, 1, (-3)], !₂[1, 1, 0], !₂[(3/2), 1, (-2)], !₂[(3/2), 1, (-1)], !₂[2, 0, (-3)], !₂[2, 0, 0]}

theorem p5u1Cert_piece : p5u1Cert.piece = p5union1 := by
  rw [Cert.piece, hullL, p5union1]
  congr 1
  simp only [p5u1Cert, p5u1Corners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

theorem p5union1_fillsSpace : FillsSpace p5union1 := p5u1Cert_piece ▸ Cert.fillsSpace p5u1Cert_check

/-- the half-turn about the line through the centroid in the direction `y` -/
def p5u1M : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]]
theorem p5u1M_ortho : OrthoR p5u1M := by simp only [OrthoR, p5u1M]; norm_num
noncomputable def p5u1S : Space ≃ᵃⁱ[ℝ] Space := isoR p5u1M p5u1M_ortho !₂[2, 0, (-3)]
theorem p5u1S_apply (z : Space) : p5u1S z = !₂[2 - z 0, z 1, (-3) - z 2] := by
  ext i; fin_cases i <;> simp [p5u1S, isoR_coord, p5u1M] <;> ring
theorem p5u1S_invol (z : Space) : p5u1S (p5u1S z) = z := by
  rw [p5u1S_apply, p5u1S_apply]; ext i; fin_cases i <;> simp

set_option maxHeartbeats 4000000 in
theorem p5u1S_sub : p5u1S '' p5union1 ⊆ p5union1 := by
  rw [p5union1, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p5u1S_apply] <;> norm_num

/-- **Goldberg's 9-XXII-1**: the half of the eleven-faced union by the plane through its 2-fold axis with normal `!₂[(1/2), 0, (-3)]` (270-2(10)) -/
def goldberg9XXII1 : Set Space := p5union1 ∩ {z | inner ℝ (!₂[(1/2), 0, (-3)] : Space) z ≤ 5}

/-- **9-XXII-1 fills space** -/
theorem goldberg9XXII1_fillsSpace : FillsSpace goldberg9XXII1 :=
  fillsSpace_half p5union1_fillsSpace (by rw [p5union1]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (by rw [p5union1]; exact convex_convexHull ℝ _) p5u1S
    (image_eq_of_invol p5u1S_invol p5u1S_sub) p5u1S_invol (ne_zero_of_coord 0 (by simp)) 5
    (fun z => by rw [p5u1S_apply]; simp [inner3] <;> ring)

end P5Join

end GoldbergRevisited
