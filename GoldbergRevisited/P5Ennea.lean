module

public import GoldbergRevisited.Hepta7XXXIV
public import GoldbergRevisited.P4Pencil
public import GoldbergRevisited.P4HexHalves
public import GoldbergRevisited.P4Tod
public import GoldbergRevisited.P4RD
public import GoldbergRevisited.P4Trap12V
public import GoldbergRevisited.P4Cell16Twelfths
public import GoldbergRevisited.P4Images
public import GoldbergRevisited.P4Slice6  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Part V: Goldberg's enneahedra that are halves, quarters and arms of known space-fillers

M. Goldberg, "On the space-filling enneahedra", Geom. Dedicata 12 (1982) 297-306, Section 2 (fragmentation). Each theorem
below uses a parent proved to fill space in Parts III and IV and a symmetry of the parent (`fillsSpace_half`, HeptaHalf):

* 9-I-1, 9-I-2, 9-I-3: the arms of Stein's star clusters (Part III, `Hepta7XXXIV`: `capPrism2`, `capPrism4`, `capPrism1`).
* 9-II, 9-II-0: every central half of every pencil cube deformed along `x = y = z` (`pcMap lam`; Part III's stretch); the
  point reflection commutes with the stretch.
* 9-III: every central half of the symmetric hexagonal prism (Part IV, `goldberg8IV_fillsSpace`), at Goldberg's plane.
* 9-IV, 9-V: quarters of the truncated octahedron (Part III's `truncOct`), each a half of a half.
* 9-VI: the nine-faced quarter of 16-I (Part IV, `cell16Quarter_fillsSpace`).
* 9-VII: every half of the ten-of-diamonds by a plane through its axis.
* 9-X, 9-X-1, 9-X-2: halves of every member of 12-II and of 12-II-0 (`cell12`, `L = 0`).
* 9-XI-1, 9-XI-2: halves of 12-V (one member, Part IV's `trap12V`) by planes through its 2-fold axis.
* 9-XII, 9-XII-0: halves through the axis of every planar linear image of 12-II and 12-II-0 (the rhombic honeycomb cells 12-III,
  12-III-0 among them); the lattice tiling of `cell12` is carried by the map (`fillsSpace_image_of_conj`).
* 9-XX: halves of the 11-faced half of 16-I by planes through its 2-fold axis.

The members, planes and Goldberg's formulas are checked exactly in the Part V study (`enneahedra_cat.py`).
-/

namespace GoldbergRevisited

open Set MeasureTheory

section Enneahedra

/-! ## 9-I: the arms of Stein's clusters -/

/-- **Goldberg's 9-I-1**: the arm of the seven-cube star cluster (a cube with the central cube's pyramid) -/
def goldberg9I1 : Set Space := capPrism2
/-- **Goldberg's 9-I-2**: the arm of the thirteen-cube cluster -/
def goldberg9I2 : Set Space := capPrism4
/-- **Goldberg's 9-I-3**: the arm of the cluster of a cube with half a cube on each face -/
def goldberg9I3 : Set Space := capPrism1

theorem goldberg9I1_fillsSpace : FillsSpace goldberg9I1 := capPrism2_fillsSpace
theorem goldberg9I2_fillsSpace : FillsSpace goldberg9I2 := capPrism4_fillsSpace
theorem goldberg9I3_fillsSpace : FillsSpace goldberg9I3 := capPrism1_fillsSpace

/-! ## 9-II, 9-II-0: central halves of the deformed pencil cube -/

theorem pcCert_circ : ∀ k, (pcCert.mot k).circOK = true := by decide +kernel

/-- **every pencil cube deformed along `x = y = z` fills space** -/
theorem pencilDef_fillsSpace (lam : ℝ) (hl : 0 < lam) : FillsSpace (pcMap lam hl '' pencil) := by
  have h := Cert.tiles_conj pcCert_check (pcMap lam hl) (fun k z => by
    rw [pcMap, circE_apply, circE_apply]
    exact Mot.linR_circL _ (pcCert_circ k) _ _ z)
  rw [pcCert_piece] at h
  exact ⟨_, _, h⟩

theorem rho0_pencil : rho0 '' pencil ⊆ pencil := by
  rw [pencil, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rho0_apply, neg3] <;> norm_num

theorem rho0_pencilDef (lam : ℝ) (hl : 0 < lam) : rho0 '' (pcMap lam hl '' pencil) = pcMap lam hl '' pencil := by
  refine image_eq_of_invol rho0_rho0 ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨rho0 x, rho0_pencil ⟨x, hx, rfl⟩, ?_⟩
  rw [rho0_apply, rho0_apply, map_neg]

/-- **every central half of every deformed pencil cube fills space** (9-II, 9-II-0 among them) -/
theorem pencilDefHalf_fillsSpace (lam : ℝ) (hl : 0 < lam) {N : Space} (hN : N ≠ 0) :
    FillsSpace (pcMap lam hl '' pencil ∩ {z | inner ℝ N z ≤ 0}) :=
  fillsSpace_half (pencilDef_fillsSpace lam hl) (isCompact_pencil.image (pcMap lam hl).continuous)
    (convex_pencil.linear_image (pcMap lam hl).toLinearMap) rho0 (rho0_pencilDef lam hl) rho0_rho0 hN 0
    (fun z => by rw [rho0_apply, inner_neg_right]; ring)

/-- **Goldberg's 9-II** (`lam = 1`: the half `z ≥ 0`, cutting the four lateral squares) -/
def goldberg9II (lam : ℝ) (hl : 0 < lam) : Set Space := pcMap lam hl '' pencil ∩ {z | inner ℝ (!₂[0, 0, -1] : Space) z ≤ 0}
/-- **Goldberg's 9-II-0** (`lam = 1`: the plane through the corners `±(1, 1, 1)`) -/
def goldberg9II0 (lam : ℝ) (hl : 0 < lam) : Set Space := pcMap lam hl '' pencil ∩ {z | inner ℝ (!₂[1, 1, -2] : Space) z ≤ 0}

theorem goldberg9II_fillsSpace (lam : ℝ) (hl : 0 < lam) : FillsSpace (goldberg9II lam hl) :=
  pencilDefHalf_fillsSpace lam hl (ne_zero_of_coord 2 (by simp))
theorem goldberg9II0_fillsSpace (lam : ℝ) (hl : 0 < lam) : FillsSpace (goldberg9II0 lam hl) :=
  pencilDefHalf_fillsSpace lam hl (ne_zero_of_coord 0 (by simp))

/-! ## 9-III: the ungulated hexagonal prism -/

/-- **Goldberg's 9-III**: the half of the symmetric hexagonal prism `hexQ w b c L dx` by the plane through its centre with normal
`(0, 3, -2)` (cutting both bases and all six lateral faces; `w = 1`, `b = c = 1/2`, `L = 2`, `dx = 0` in the study) -/
def goldberg9III (w b c L dx : ℝ) : Set Space := goldberg8IV w b c L dx 0 3 (-2) (-L)

theorem goldberg9III_fillsSpace {w b c L dx : ℝ} (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) :
    FillsSpace (goldberg9III w b c L dx) :=
  goldberg8IV_fillsSpace hw hb hc hL (fun h => by norm_num at h) (by ring)

/-! ## 9-IV, 9-V: quarters of the truncated octahedron -/

theorem isCompact_truncOct : IsCompact truncOct := by
  unfold truncOct toPts; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
theorem convex_truncOct : Convex ℝ truncOct := convex_convexHull ℝ _

def p5mX : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]]
theorem p5mX_ortho : OrthoR p5mX := by simp only [OrthoR, p5mX]; norm_num
/-- the half-turn `(x, -y, -z)` -/
noncomputable def p5sX : Space ≃ᵃⁱ[ℝ] Space := isoR p5mX p5mX_ortho 0
theorem p5sX_apply (z : Space) : p5sX z = !₂[z 0, -z 1, -z 2] := by
  ext i; fin_cases i <;> simp [p5sX, isoR_coord, p5mX]
theorem p5sX_sX (z : Space) : p5sX (p5sX z) = z := by
  rw [p5sX_apply, p5sX_apply]; ext i; fin_cases i <;> simp

def p5mW : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 0, -1], ![0, -1, 0]]
theorem p5mW_ortho : OrthoR p5mW := by simp only [OrthoR, p5mW]; norm_num
/-- the half-turn `(x, -z, -y)` -/
noncomputable def p5sW : Space ≃ᵃⁱ[ℝ] Space := isoR p5mW p5mW_ortho 0
theorem p5sW_apply (z : Space) : p5sW z = !₂[z 0, -z 2, -z 1] := by
  ext i; fin_cases i <;> simp [p5sW, isoR_coord, p5mW]
theorem p5sW_sW (z : Space) : p5sW (p5sW z) = z := by
  rw [p5sW_apply, p5sW_apply]; ext i; fin_cases i <;> simp

theorem to_sub_of {f : Space ≃ᵃⁱ[ℝ] Space} (h : ∀ v ∈ toPts, f v ∈ toPts) : f '' truncOct ⊆ truncOct := by
  rw [truncOct, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  exact subset_convexHull ℝ _ (h v hv)

set_option maxHeartbeats 4000000 in
theorem p5sX_to : p5sX '' truncOct ⊆ truncOct := to_sub_of (fun v hv => by
  simp only [toPts, mem_insert_iff, mem_singleton_iff] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p5sX_apply] <;> norm_num)

set_option maxHeartbeats 4000000 in
theorem p5sW_to : p5sW '' truncOct ⊆ truncOct := to_sub_of (fun v hv => by
  simp only [toPts, mem_insert_iff, mem_singleton_iff] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p5sW_apply] <;> norm_num)

set_option maxHeartbeats 4000000 in
theorem rho0_to : rho0 '' truncOct ⊆ truncOct := to_sub_of (fun v hv => by
  simp only [toPts, mem_insert_iff, mem_singleton_iff] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rho0_apply, neg3] <;> norm_num)

set_option maxHeartbeats 4000000 in
theorem sigZ_to : sigZ '' truncOct ⊆ truncOct := to_sub_of (fun v hv => by
  simp only [toPts, mem_insert_iff, mem_singleton_iff] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sigZ_apply] <;> norm_num)

/-- the half `y ≤ z` of the truncated octahedron -/
def toHalfYZ : Set Space := truncOct ∩ {z | inner ℝ (!₂[0, 1, -1] : Space) z ≤ 0}

theorem toHalfYZ_fillsSpace : FillsSpace toHalfYZ :=
  fillsSpace_half truncOct_fillsSpace isCompact_truncOct convex_truncOct p5sX (image_eq_of_invol p5sX_sX p5sX_to) p5sX_sX
    (ne_zero_of_coord 1 (by simp)) 0 (fun z => by rw [p5sX_apply]; simp [inner3] <;> ring)

theorem p5sW_toHalfYZ : p5sW '' toHalfYZ = toHalfYZ := by
  refine image_eq_of_invol p5sW_sW ?_
  rintro _ ⟨z, ⟨hz, hz2⟩, rfl⟩
  refine ⟨p5sW_to ⟨z, hz, rfl⟩, ?_⟩
  simp only [mem_ofPred_eq, mem_setOf_eq, inner3, p5sW_apply] at hz2 ⊢
  simp at hz2 ⊢; linarith

/-- **Goldberg's 9-IV**: the quarter of the truncated octahedron by the planes `y = z` and `y = -z` (through the four-fold
axis `x`, cutting the squares `x = ±2` into congruent quadrilaterals) -/
def goldberg9IV : Set Space := toHalfYZ ∩ {z | inner ℝ (!₂[0, 1, 1] : Space) z ≤ 0}

theorem goldberg9IV_fillsSpace : FillsSpace goldberg9IV :=
  fillsSpace_half toHalfYZ_fillsSpace (isCompact_truncOct.inter_right (isClosed_halfSpace _ _))
    (convex_truncOct.inter (convex_halfSpace _ _)) p5sW p5sW_toHalfYZ p5sW_sW (ne_zero_of_coord 1 (by simp)) 0
    (fun z => by rw [p5sW_apply]; simp [inner3] <;> ring)

/-- the half `z ≥ 0` of the truncated octahedron -/
def toUp : Set Space := truncOct ∩ {z | inner ℝ (!₂[0, 0, -1] : Space) z ≤ 0}

theorem toUp_fillsSpace : FillsSpace toUp :=
  fillsSpace_half truncOct_fillsSpace isCompact_truncOct convex_truncOct rho0 (image_eq_of_invol rho0_rho0 rho0_to) rho0_rho0
    (ne_zero_of_coord 2 (by simp)) 0 (fun z => by rw [rho0_apply]; simp [inner3])

theorem sigZ_toUp : sigZ '' toUp = toUp := by
  refine image_eq_of_invol sigZ_sigZ ?_
  rintro _ ⟨z, ⟨hz, hz2⟩, rfl⟩
  refine ⟨sigZ_to ⟨z, hz, rfl⟩, ?_⟩
  simp only [mem_ofPred_eq, mem_setOf_eq, inner3, sigZ_apply] at hz2 ⊢
  simpa using hz2

/-- **every quarter of the truncated octahedron by `z = 0` and a plane through the `z`-axis fills space** -/
theorem toQuarterZ_fillsSpace {n₀ n₁ : ℝ} (hn : ¬ (n₀ = 0 ∧ n₁ = 0)) :
    FillsSpace (toUp ∩ {z | inner ℝ (!₂[n₀, n₁, 0] : Space) z ≤ 0}) := by
  refine fillsSpace_half toUp_fillsSpace (isCompact_truncOct.inter_right (isClosed_halfSpace _ _))
    (convex_truncOct.inter (convex_halfSpace _ _)) sigZ sigZ_toUp sigZ_sigZ ?_ 0 ?_
  · intro h0; apply hn
    exact ⟨by simpa using congrArg (fun z : Space => z 0) h0, by simpa using congrArg (fun z : Space => z 1) h0⟩
  · intro z; rw [sigZ_apply]; simp [inner3] <;> ring

/-- **Goldberg's 9-V**: the quarter of the truncated octahedron by `z = 0` (through the diagonals of the squares `x = ±2`,
`y = ±2`) and the plane `x = 3y` -/
def goldberg9V : Set Space := toUp ∩ {z | inner ℝ (!₂[1, -3, 0] : Space) z ≤ 0}

theorem goldberg9V_fillsSpace : FillsSpace goldberg9V := toQuarterZ_fillsSpace (fun h => one_ne_zero h.1)

/-! ## 9-VI: the nine-faced quarter of 16-I (Part IV) -/

/-- **Goldberg's 9-VI**: the part of 16-I nearest one of its four corners of degree 3, `(2, 2, 2)` (Part IV's `cell16Quarter`) -/
def goldberg9VI : Set Space := cell16Quarter

theorem goldberg9VI_fillsSpace : FillsSpace goldberg9VI := cell16Quarter_fillsSpace

/-! ## 9-VII: halves of the ten-of-diamonds through its axis -/

/-- **every half of the ten-of-diamonds by a plane through its axis fills space** -/
theorem todHalf_fillsSpace {n₀ n₁ : ℝ} (hn : ¬ (n₀ = 0 ∧ n₁ = 0)) :
    FillsSpace (tod ∩ {z | inner ℝ (!₂[n₀, n₁, 0] : Space) z ≤ 0}) := by
  refine fillsSpace_half tod_fillsSpace isCompact_tod convex_tod sigZ (image_eq_of_invol sigZ_sigZ sigZ_tod) sigZ_sigZ ?_ 0 ?_
  · intro h0; apply hn
    exact ⟨by simpa using congrArg (fun z : Space => z 0) h0, by simpa using congrArg (fun z : Space => z 1) h0⟩
  · intro z; rw [sigZ_apply]; simp [inner3] <;> ring

/-- **Goldberg's 9-VII**: the half of the ten-of-diamonds by the plane `x = 3y` through its axis (through no corner) -/
def goldberg9VII : Set Space := tod ∩ {z | inner ℝ (!₂[1, -3, 0] : Space) z ≤ 0}

theorem goldberg9VII_fillsSpace : FillsSpace goldberg9VII := todHalf_fillsSpace (fun h => one_ne_zero h.1)

/-! ## 9-X, 9-X-1, 9-X-2: halves of 12-II and 12-II-0 -/

/-- **Goldberg's 9-X** (`L > 0`) **and 9-X-2** (`L = 0`): the half `z ≥ 0` of 12-II, 12-II-0 (Part IV's `cell12Up`) -/
def goldberg9X (a b u w L : ℝ) : Set Space := cell12Up a b u w L

theorem goldberg9X_fillsSpace {a b u w L : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hw : 0 < w) (hL : 0 ≤ L) :
    FillsSpace (goldberg9X a b u w L) := cell12Up_fillsSpace ha hb hu hw hL

set_option maxHeartbeats 4000000 in
theorem p5sX_cell12 {a b u w L : ℝ} : p5sX '' cell12 a b u w L ⊆ cell12 a b u w L := by
  rw [cell12, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [c12Pts, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [p5sX_apply, c12Pts]

/-- **every half of every member of 12-II (and 12-II-0) by a plane through the axis `x` fills space** (9-X-1 among them) -/
theorem cell12HalfX_fillsSpace {a b u w L : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hw : 0 < w) (hL : 0 ≤ L)
    {n₁ n₂ : ℝ} (hn : ¬ (n₁ = 0 ∧ n₂ = 0)) :
    FillsSpace (cell12 a b u w L ∩ {z | inner ℝ (!₂[0, n₁, n₂] : Space) z ≤ 0}) := by
  refine fillsSpace_half (cell12_fillsSpace ha hb hu hw hL) (isCompact_cell12 a b u w L) (convex_cell12 a b u w L) p5sX
    (image_eq_of_invol p5sX_sX p5sX_cell12) p5sX_sX ?_ 0 ?_
  · intro h0; apply hn
    exact ⟨by simpa using congrArg (fun z : Space => z 1) h0, by simpa using congrArg (fun z : Space => z 2) h0⟩
  · intro z; rw [p5sX_apply]; simp [inner3] <;> ring

/-- **Goldberg's 9-X-1**: the half of 12-II by the plane `2y = 3z` through the axis `x` (`a = 1`, `b = 3/2`, `u = 1/2`,
`w = 1/3`, `L = 1` in the study) -/
def goldberg9X1 (a b u w L : ℝ) : Set Space := cell12 a b u w L ∩ {z | inner ℝ (!₂[0, 2, -3] : Space) z ≤ 0}

theorem goldberg9X1_fillsSpace {a b u w L : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hw : 0 < w) (hL : 0 ≤ L) :
    FillsSpace (goldberg9X1 a b u w L) := cell12HalfX_fillsSpace ha hb hu hw hL (fun h => by norm_num at h)

/-! ## 9-XI-1, 9-XI-2: halves of 12-V through its 2-fold axis -/

def p5mY : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]]
theorem p5mY_ortho : OrthoR p5mY := by simp only [OrthoR, p5mY]; norm_num
/-- the half-turn `(-x, y, -z)` about the axis `y` -/
noncomputable def p5sY : Space ≃ᵃⁱ[ℝ] Space := isoR p5mY p5mY_ortho 0
theorem p5sY_apply (z : Space) : p5sY z = !₂[-z 0, z 1, -z 2] := by
  ext i; fin_cases i <;> simp [p5sY, isoR_coord, p5mY]
theorem p5sY_sY (z : Space) : p5sY (p5sY z) = z := by
  rw [p5sY_apply, p5sY_apply]; ext i; fin_cases i <;> simp

set_option maxHeartbeats 4000000 in
theorem p5sY_trap : p5sY '' trap12V ⊆ trap12V := by
  rw [trap12V, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [trapPts, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [p5sY_apply, trapPts] <;> norm_num

/-- **every half of 12-V by a plane through its 2-fold axis `y` fills space** (9-XI-1 and 9-XI-2 among them) -/
theorem trapHalfY_fillsSpace {n₀ n₂ : ℝ} (hn : ¬ (n₀ = 0 ∧ n₂ = 0)) :
    FillsSpace (trap12V ∩ {z | inner ℝ (!₂[n₀, 0, n₂] : Space) z ≤ 0}) := by
  refine fillsSpace_half trap12V_fillsSpace isCompact_trap12V convex_trap12V p5sY (image_eq_of_invol p5sY_sY p5sY_trap)
    p5sY_sY ?_ 0 ?_
  · intro h0; apply hn
    exact ⟨by simpa using congrArg (fun z : Space => z 0) h0, by simpa using congrArg (fun z : Space => z 2) h0⟩
  · intro z; rw [p5sY_apply]; simp [inner3] <;> ring

/-- **Goldberg's 9-XI-1**: the half `z ≤ 0` of 12-V -/
def goldberg9XI1 : Set Space := trap12V ∩ {z | inner ℝ (!₂[0, 0, 1] : Space) z ≤ 0}
/-- **Goldberg's 9-XI-2**: the half of 12-V by the plane `4x = 3z` through its 2-fold axis -/
def goldberg9XI2 : Set Space := trap12V ∩ {z | inner ℝ (!₂[4, 0, -3] : Space) z ≤ 0}

theorem goldberg9XI1_fillsSpace : FillsSpace goldberg9XI1 := trapHalfY_fillsSpace (fun h => by norm_num at h)
theorem goldberg9XI2_fillsSpace : FillsSpace goldberg9XI2 := trapHalfY_fillsSpace (fun h => by norm_num at h)

/-! ## 9-XII, 9-XII-0: halves of the rhombic honeycomb cells 12-III, 12-III-0 -/

/-- the planar linear map `(x, y, z) ↦ (p x + q y, r x + s y, z)` -/
noncomputable def p5F (p q r s : ℝ) : Space →ₗ[ℝ] Space := colMap !₂[p, r, 0] !₂[q, s, 0] !₂[0, 0, 1]

theorem p5F_det {p q r s : ℝ} (h : p * s - q * r ≠ 0) : LinearMap.det (p5F p q r s) ≠ 0 := by
  rw [p5F, det_colMap]
  have e : rdet !₂[p, r, 0] !₂[q, s, 0] !₂[0, 0, 1] = p * s - q * r := by first | (simp [rdet]; ring) | simp [rdet]
  rw [e]; exact h

noncomputable def p5E {p q r s : ℝ} (h : p * s - q * r ≠ 0) : Space ≃L[ℝ] Space :=
  (LinearMap.equivOfDetNeZero (p5F p q r s) (p5F_det h)).toContinuousLinearEquiv

theorem p5E_apply {p q r s : ℝ} (h : p * s - q * r ≠ 0) (z : Space) :
    p5E h z = !₂[p * z 0 + q * z 1, r * z 0 + s * z 1, z 2] := by
  show p5F p q r s z = _
  ext i; fin_cases i <;> simp [p5F, colMap] <;> ring

/-- **every planar linear image of every member of 12-II fills space** (the lattice tiling is carried by the map) -/
theorem cell12Image_fillsSpace {a b u w L p q r s : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hw : 0 < w) (hL : 0 ≤ L)
    (h : p * s - q * r ≠ 0) : FillsSpace (p5E h '' cell12 a b u w L) :=
  fillsSpace_image_of_conj (fun _ => AffineIsometryEquiv.refl ℝ Space) (fun _ => AffineIsometryEquiv.refl ℝ Space)
    (c12B a b u w L) (p5E h) (cell12_isTiling ha hb hu hw hL) (fun _ _ => rfl)

theorem sigZ_p5E {p q r s : ℝ} (h : p * s - q * r ≠ 0) (z : Space) : sigZ (p5E h z) = p5E h (sigZ z) := by
  rw [sigZ_apply, sigZ_apply, p5E_apply, p5E_apply]; ext i; fin_cases i <;> simp <;> ring

theorem sigZ_cell12Image {a b u w L p q r s : ℝ} (h : p * s - q * r ≠ 0) :
    sigZ '' (p5E h '' cell12 a b u w L) = p5E h '' cell12 a b u w L := by
  refine image_eq_of_invol sigZ_sigZ ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨sigZ x, sigZ_cell12 ⟨x, hx, rfl⟩, (sigZ_p5E h x).symm⟩

/-- **every half by a plane through the axis of every planar linear image of 12-II and 12-II-0 fills space**: the rhombic
honeycomb cells 12-III, 12-III-0 (and the parallelogram cells) among them; 9-XII and 9-XII-0 -/
theorem cell12ImageHalf_fillsSpace {a b u w L p q r s : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hw : 0 < w) (hL : 0 ≤ L)
    (h : p * s - q * r ≠ 0) {n₀ n₁ : ℝ} (hn : ¬ (n₀ = 0 ∧ n₁ = 0)) :
    FillsSpace (p5E h '' cell12 a b u w L ∩ {z | inner ℝ (!₂[n₀, n₁, 0] : Space) z ≤ 0}) := by
  refine fillsSpace_half (cell12Image_fillsSpace ha hb hu hw hL h) ((isCompact_cell12 a b u w L).image (p5E h).continuous)
    ((convex_cell12 a b u w L).linear_image (p5E h).toLinearMap) sigZ (sigZ_cell12Image h) sigZ_sigZ ?_ 0 ?_
  · intro h0; apply hn
    exact ⟨by simpa using congrArg (fun z : Space => z 0) h0, by simpa using congrArg (fun z : Space => z 1) h0⟩
  · intro z; rw [sigZ_apply]; simp [inner3] <;> ring

/-- **Goldberg's 12-III** (the symmetric rhombic honeycomb cell; `L = 0`: 12-III-0): the square cell `cell12 1 1 u u L`
mapped by `(x, y) ↦ (p (x - y), q (x + y))`, plan the rhombus with corners `(±2p, 0)`, `(0, ±2q)` -/
noncomputable def rhomb12 (u L p q : ℝ) (h : p * q - (-p) * q ≠ 0) : Set Space := p5E h '' cell12 1 1 u u L

/-- **Goldberg's 9-XII** (`L > 0`) **and 9-XII-0** (`L = 0`): the half of the rhombic honeycomb cell by the plane through its
axis `y = 0` through two opposite corners of the rhombus (the member `u = 1/2`, `L = 1` or `0`, `p = 1`, `q = 2` in the study) -/
noncomputable def goldberg9XII (u L p q : ℝ) (h : p * q - (-p) * q ≠ 0) : Set Space :=
  rhomb12 u L p q h ∩ {z | inner ℝ (!₂[0, 1, 0] : Space) z ≤ 0}

theorem goldberg9XII_fillsSpace {u L p q : ℝ} (hu : 0 < u) (hL : 0 ≤ L) (h : p * q - (-p) * q ≠ 0) :
    FillsSpace (goldberg9XII u L p q h) :=
  cell12ImageHalf_fillsSpace one_pos one_pos hu hu hL h (fun h => one_ne_zero h.2)

/-! ## 9-XX: halves of the 11-faced half of 16-I -/

/-- **every half of the 11-faced half of 16-I by a plane through its 2-fold axis `x` fills space** -/
theorem cell16HalfHalf_fillsSpace {n₁ n₂ : ℝ} (hn : ¬ (n₁ = 0 ∧ n₂ = 0)) :
    FillsSpace (cell16Half ∩ {z | inner ℝ (!₂[0, n₁, n₂] : Space) z ≤ 0}) := by
  refine fillsSpace_half cell16Half_fillsSpace isCompact_cell16Half convex_cell16Half c16HX c16HX_cell16Half c16HX_c16HX ?_ 0 ?_
  · intro h0; apply hn
    exact ⟨by simpa using congrArg (fun z : Space => z 1) h0, by simpa using congrArg (fun z : Space => z 2) h0⟩
  · intro z; rw [c16HX_apply]; simp [inner3] <;> ring

/-- **Goldberg's 9-XX**: the half of the 11-faced half of 16-I by the plane `y = -3z` through its 2-fold axis -/
def goldberg9XX : Set Space := cell16Half ∩ {z | inner ℝ (!₂[0, 1, 3] : Space) z ≤ 0}

theorem goldberg9XX_fillsSpace : FillsSpace goldberg9XX := cell16HalfHalf_fillsSpace (fun h => one_ne_zero h.1)

end Enneahedra

end GoldbergRevisited
