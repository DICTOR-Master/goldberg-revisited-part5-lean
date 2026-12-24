module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5Stretch
public import GoldbergRevisited.P5Tri18  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 9-XXX (half of the 12-faced union of four 7-XXIX) fills space

M. Goldberg, "On the space-filling enneahedra", Geom. Dedicata 12 (1982), Section 3: four of the parts 7-XXIX of the equilateral
triangular prism, two of each hand, make a "12-faced space-filler (66-92)"; "A plane through the axis of" it "will divide it into
two congruent nine-faced parts designated by 9-XXX" (table: 17 edges, 1044-46).

**The pieces** (one member, pinwheel fraction `f = 1/4`): Part III's sixth `pin3 (1/4) 0` of the triangular prism, its mirror image in
a side of the prism, and the mirror images of both in the base plane: a convex solid with twelve faces, 66-92, 21 edges. Its 2-fold
axis is the line where the side plane meets the base plane; the plane through that axis with frame normal `(1, -1, -1)` halves it
into two parts 1044-46 with 17 edges (exact, `pinunions9.py` and `gen_p5_tri.py` of the Part V study).

* the tiling of the union: prisms mirrored in their sides and layers mirrored in their bases; six motions about the axis of the
  central prism and the lattice `T (2,-1,0)`, `T (1,1,0)`, `T (0,0,4)`; certificate `p5t30Cert`.
* `goldberg9XXX_fillsSpace`: the half, by the half-turn (`fillsSpace_half`).

**The frame.** The pieces of the equilateral triangular prism have `√3` in their corners. In the triangular frame `(u, v, z)`
(`x = u + v/2`, `y = √3/2 · v`) the corners are rational, and the linear map `T (u, v, z) = u (1,-1,0) + v (1,0,-1) + z (1,1,1)`
carries the frame into space so that `T` is a similarity on the member of height `H = √6/2` (circumradius 1): `(1,-1,0)` and
`(1,0,-1)` are 60 degrees apart and of length `√2`, and `(1,1,1)` is perpendicular to both, of length `√3 = √2 · √6/2`. So the piece
below is that member, scaled by `√2` and placed with the axis of the prism along `(1,1,1)`; there the turns by 120 degrees about the
axis, the half-turns about the horizontal 2-fold axes and the mirrors are rational orthogonal matrices, and the certificate of
`Tiling.lean` applies (generated and checked exactly by `scripts/gen_p5_tri.py` of the Part V study; checked here by `decide +kernel`).
-/

namespace GoldbergRevisited

open Set

section P5Tri30

/-- the corners of the twelve-faced union of four sixths `pin3 (1/4) 0` (two of each hand) -/
def p5t30Corners : List Q3 := [![-5/2, -15/4, -11/4], ![-2, -3, -1], ![-2, -2, -2], ![-3/2, -5/4, -1/4], ![-1, -3, -2], ![-1/4, -9/4, -1/2], ![-1/4, -3/2, -5/4], ![0, -1, 1], ![0, 0, 0], ![1, -1, 0], ![3/2, 1/4, 5/4]]

/-- the six motions: the turns by 120 degrees about `(1,1,1)` and the half-turns about the three 2-fold axes perpendicular to it -/
def p5t30Mots : Fin 6 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![0, 0, 0]⟩]

def p5t30Cert : Cert where
  corners := p5t30Corners
  m := 6
  mot := p5t30Mots
  basis := ![![1, -2, 1], ![2, -1, -1], ![4, 4, 4]]
  reach := 1
  normals := [![1, -1, 0], ![4, 1, -5], ![1, 1, -5], ![0, 1, -1], ![1, 0, -1], ![1, -5, 1], ![4, -5, 1], ![5, -1, -4], ![1, -5, 4], ![1, 4, -5], ![5, -4, -1], ![5, -7, 5], ![5, 5, -7], ![7, -5, -5], ![5, -1, -1], ![1, -3, 1], ![1, 1, -3], ![3, -1, -1], ![1, -1, -1], ![1, -1, 1], ![1, 1, -1], ![3, 15, -13], ![3, -13, 15], ![11, -9, -5], ![11, -5, -9], ![13, -3, -15], ![15, 3, -13], ![5, -11, 9], ![9, -11, 5], ![15, -13, 3], ![13, -15, -3], ![9, 5, -11], ![5, 9, -11]]
  tets := [(0, 1, 3, 7), (0, 1, 5, 7), (0, 2, 3, 8), (0, 2, 6, 8), (0, 3, 7, 10), (0, 3, 10, 8), (0, 4, 5, 9), (0, 4, 6, 9), (0, 5, 7, 10), (0, 5, 10, 9), (0, 6, 8, 10), (0, 6, 10, 9)]

theorem p5t30Cert_rest : (p5t30Cert.orthoOK && p5t30Cert.normalsOK && p5t30Cert.detOK && p5t30Cert.tetsIdxOK &&
    p5t30Cert.tetSepOK && p5t30Cert.volOK) = true := by decide +kernel

theorem p5t30Cert_reach0 : (p5t30Cert.allCorners.all fun u => p5t30Cert.allCorners.all fun w =>
    decide (dotQ (p5t30Cert.dual 0) u - dotQ (p5t30Cert.dual 0) w < ((p5t30Cert.reach : ℚ) + 1) * p5t30Cert.delta)) = true := by
  decide +kernel

theorem p5t30Cert_reach1 : (p5t30Cert.allCorners.all fun u => p5t30Cert.allCorners.all fun w =>
    decide (dotQ (p5t30Cert.dual 1) u - dotQ (p5t30Cert.dual 1) w < ((p5t30Cert.reach : ℚ) + 1) * p5t30Cert.delta)) = true := by
  decide +kernel

theorem p5t30Cert_reach2 : (p5t30Cert.allCorners.all fun u => p5t30Cert.allCorners.all fun w =>
    decide (dotQ (p5t30Cert.dual 2) u - dotQ (p5t30Cert.dual 2) w < ((p5t30Cert.reach : ℚ) + 1) * p5t30Cert.delta)) = true := by
  decide +kernel

theorem p5t30Cert_row0 : p5t30Cert.sepRow ⟨0, by decide⟩ = true := by decide +kernel

theorem p5t30Cert_row1 : p5t30Cert.sepRow ⟨1, by decide⟩ = true := by decide +kernel

theorem p5t30Cert_row2 : p5t30Cert.sepRow ⟨2, by decide⟩ = true := by decide +kernel

theorem p5t30Cert_row3 : p5t30Cert.sepRow ⟨3, by decide⟩ = true := by decide +kernel

theorem p5t30Cert_row4 : p5t30Cert.sepRow ⟨4, by decide⟩ = true := by decide +kernel

theorem p5t30Cert_row5 : p5t30Cert.sepRow ⟨5, by decide⟩ = true := by decide +kernel

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5t30Cert_check : p5t30Cert.check = true :=
  Cert.check_of_parts p5t30Cert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5t30Cert_reach0, p5t30Cert_reach1, p5t30Cert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 6 := hi
      interval_cases i
      exacts [p5t30Cert_row0, p5t30Cert_row1, p5t30Cert_row2, p5t30Cert_row3, p5t30Cert_row4, p5t30Cert_row5])


/-- the union of four sixths `pin3 (1/4) 0` of the equilateral triangular prism (two of each hand: the sixth, its mirror image in a side,
the mirror images of both in the base plane; twelve faces, 66-92; height `√6/2`, scaled by `√2`, axis along `(1,1,1)`) -/
def union9XXX : Set Space := convexHull ℝ {!₂[(-5/2), (-15/4), (-11/4)], !₂[(-2), (-3), (-1)], !₂[(-2), (-2), (-2)], !₂[(-3/2), (-5/4), (-1/4)], !₂[(-1), (-3), (-2)], !₂[(-1/4), (-9/4), (-1/2)], !₂[(-1/4), (-3/2), (-5/4)], !₂[0, (-1), 1], !₂[0, 0, 0], !₂[1, (-1), 0], !₂[(3/2), (1/4), (5/4)]}

theorem p5t30Cert_piece : p5t30Cert.piece = union9XXX := by
  rw [Cert.piece, hullL, union9XXX]
  congr 1
  simp only [p5t30Cert, p5t30Corners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **the twelve-faced union of four 7-XXIX fills space** -/
theorem union9XXX_fillsSpace : FillsSpace union9XXX := p5t30Cert_piece ▸ Cert.fillsSpace p5t30Cert_check


/-- the half-turn about the 2-fold axis of the union -/
noncomputable def p5t30M : Fin 3 → Fin 3 → ℝ := ![![(1/3), (-2/3), (-2/3)], ![(-2/3), (-2/3), (1/3)], ![(-2/3), (1/3), (-2/3)]]
theorem p5t30M_ortho : OrthoR p5t30M := by simp only [OrthoR, p5t30M]; norm_num
noncomputable def p5t30S : Space ≃ᵃⁱ[ℝ] Space := isoR p5t30M p5t30M_ortho !₂[(-2), (-3), (-1)]
theorem p5t30S_apply (z : Space) : p5t30S z = !₂[(-2) + ((1/3) * z 0 + (-2/3) * z 1 + (-2/3) * z 2), (-3) + ((-2/3) * z 0 + (-2/3) * z 1 + (1/3) * z 2), (-1) + ((-2/3) * z 0 + (1/3) * z 1 + (-2/3) * z 2)] := by
  ext i; fin_cases i <;> simp [p5t30S, isoR_coord, p5t30M]
theorem p5t30S_invol (z : Space) : p5t30S (p5t30S z) = z := by
  rw [p5t30S_apply, p5t30S_apply]; ext i; fin_cases i <;> simp <;> ring

set_option maxHeartbeats 4000000 in
theorem p5t30S_sub : p5t30S '' union9XXX ⊆ union9XXX := by
  rw [union9XXX, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p5t30S_apply] <;> norm_num

/-- **Goldberg's 9-XXX** (one member): the half of the twelve-faced union by the plane through its 2-fold axis with normal `(-1, -4, 2)` (1044-46) -/
def goldberg9XXX : Set Space := union9XXX ∩ {z | inner ℝ (!₂[(-1), (-4), 2] : Space) z ≤ 6}

/-- **9-XXX fills space** -/
theorem goldberg9XXX_fillsSpace : FillsSpace goldberg9XXX :=
  fillsSpace_half union9XXX_fillsSpace (by rw [union9XXX]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (by rw [union9XXX]; exact convex_convexHull ℝ _) p5t30S
    (image_eq_of_invol p5t30S_invol p5t30S_sub) p5t30S_invol (ne_zero_of_coord 0 (by simp)) 6
    (fun z => by rw [p5t30S_apply]; simp [inner3]; ring)


/-- the stretch along `(1,1,1)` commutes with the six motions -/
theorem p5t30_commute (a : ℝ) (ha : a ≠ 0) (k : Fin 6) (z : Space) :
    (p5t30Mots k).linR (stretchL a ha z) = stretchL a ha ((p5t30Mots k).linR z) := by
  rw [stretchL_apply, stretchL_apply]
  ext i; fin_cases k <;> fin_cases i <;> simp [Mot.linR_apply, p5t30Mots, Octahedra.stretch111] <;> first | ring1 | (left; ring1)

/-- the stretched twelve-faced union fills space: the image of the member under the stretch by `a > 0` along the axis of the prism -/
theorem union9XXX_stretch_fillsSpace {a : ℝ} (ha : 0 < a) : FillsSpace (Octahedra.stretch111 a '' union9XXX) := by
  rw [stretchL_coe a ha.ne', ← p5t30Cert_piece]
  exact Cert.fillsSpace_image p5t30Cert p5t30Cert_check _ (p5t30_commute a ha.ne')

/-- **9-XXX of every height fills space**: the image of the member under the stretch by `a > 0` along the axis of the prism -/
theorem goldberg9XXX_stretch_fillsSpace {a : ℝ} (ha : 0 < a) : FillsSpace (Octahedra.stretch111 a '' goldberg9XXX) := by
  have ha' : a ≠ 0 := ha.ne'
  let N : Space := !₂[(-1) + (a⁻¹ - 1) * (-1), (-4) + (a⁻¹ - 1) * (-1), 2 + (a⁻¹ - 1) * (-1)]
  let σ : Space ≃ᵃⁱ[ℝ] Space := isoR p5t30M p5t30M_ortho (Octahedra.stretch111 a !₂[(-2), (-3), (-1)])
  have hin : ∀ y : Space, inner ℝ N (Octahedra.stretch111 a y) = inner ℝ (!₂[(-1), (-4), 2] : Space) y := by
    intro y; simp [inner3, N, Octahedra.stretch111]; field_simp; ring
  have hconj : ∀ y : Space, σ (Octahedra.stretch111 a y) = Octahedra.stretch111 a (p5t30S y) := by
    intro y; rw [p5t30S_apply]; ext i; fin_cases i <;> simp [σ, isoR_coord, p5t30M, Octahedra.stretch111] <;> ring
  have hsurj : ∀ z : Space, ∃ y, Octahedra.stretch111 a y = z := fun z =>
    ⟨(stretchL a ha').symm z, by rw [← stretchL_apply a ha']; simp⟩
  have hset : Octahedra.stretch111 a '' goldberg9XXX = (Octahedra.stretch111 a '' union9XXX) ∩ {z | inner ℝ N z ≤ 6} := by
    ext z; constructor
    · rintro ⟨y, ⟨hy, hy2⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by simp only [mem_ofPred_eq] at hy2 ⊢; rw [hin]; exact hy2⟩
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      exact ⟨y, ⟨hy, by simp only [mem_ofPred_eq] at hz ⊢; rw [hin] at hz; exact hz⟩, rfl⟩
  rw [hset]
  have hU : IsCompact union9XXX := by rw [union9XXX]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  have hUv : Convex ℝ union9XXX := by rw [union9XXX]; exact convex_convexHull ℝ _
  have hσσ : ∀ z, σ (σ z) = z := by
    intro z; obtain ⟨y, rfl⟩ := hsurj z; rw [hconj, hconj, p5t30S_invol]
  refine fillsSpace_half (union9XXX_stretch_fillsSpace ha)
    (by rw [stretchL_coe a ha']; exact hU.image (stretchL a ha').continuous)
    (by rw [stretchL_coe a ha']; exact hUv.is_linear_image (stretchL a ha').toLinearEquiv.toLinearMap.isLinear)
    σ ?_ hσσ ?_ 6 ?_
  · rw [image_image]
    have : (fun y => σ (Octahedra.stretch111 a y)) = fun y => Octahedra.stretch111 a (p5t30S y) := funext hconj
    rw [this, ← image_image (Octahedra.stretch111 a) p5t30S, image_eq_of_invol p5t30S_invol p5t30S_sub]
  · intro h
    have h0 : N 0 = 0 := by rw [h]; rfl
    have h1 : N 1 = 0 := by rw [h]; rfl
    simp [N] at h0 h1; linarith
  · intro z; obtain ⟨y, rfl⟩ := hsurj z
    rw [hconj, hin, hin, p5t30S_apply]; simp [inner3]; ring


end P5Tri30

end GoldbergRevisited
