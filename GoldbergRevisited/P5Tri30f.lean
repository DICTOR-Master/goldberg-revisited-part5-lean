module

public import GoldbergRevisited.P7XMedFill
public import GoldbergRevisited.P5Tri30
public import GoldbergRevisited.Statement5f

@[expose] public section

/-!
# Goldberg's 9-XXX at every pinwheel fraction (Part V, version 3)

M. Goldberg, "On the space-filling enneahedra", Geom. Dedicata 12 (1982), Section 3: four 7-XXIX, two of each hand, make a
"12-faced space-filler (66-92)", and a plane through its axis divides it into two congruent nine-faced parts 9-XXX (1044-46).
`P5Tri30.lean` proves this for the member `f = 1/4` of the pinwheel family, by a certificate. Here it is proved for every
`0 < f ≤ 1/2` and every height, from the tiling of the union of four pieces `pin3 f 0` by Part VII (`mxK_isTiling`,
`P7XMedFill.lean`, vendored from the Part VII entry).

* `p5fE`: the linear map `(x, y, z) ↦ x (1,-1,0) + y (√3/3)(1,1,-2) + z (1,1,1)` from the height-1 frame of Part VII to the frame
  of `union9XXX` (the triangular frame `(u, v, z)` followed by `T (u, v, z) = u (1,-1,0) + v (1,0,-1) + z (1,1,1)` of
  `P5Tri30.lean`). It carries the fourteen corners `mxV f 0` of the union onto the eleven corners of `union9XXXf f`
  (`p5f_corners`), so `p5fE '' mxK f 0 = union9XXXf f`.
* `p5f_conj`: `p5fE` followed by the stretch along `(1,1,1)` carries the six motions `hex6` of Part VII to the six rational
  motions of `P5Tri30.lean` (turns by 120 degrees about `(1,1,1)`, half-turns about the 2-fold axes perpendicular to it): the
  horizontal part of `p5fE` is `√2` times an isometry and its vertical part is along the axis. So the tiling of Part VII goes over
  to a tiling by isometric copies (`tiles_map`): `union9XXXf_stretch_fillsSpace`.
* The half-turn `p5t30S` of `P5Tri30.lean` permutes the corners of `union9XXXf f` for every `f` (the 2-fold axis
  `{u - v = 1, z = -1}` and the plane `-x - 4y + 2z = 6` through it do not depend on `f`), so the half fills space by
  `fillsSpace_half`, as for `f = 1/4`: `goldberg9XXXf_stretch_fillsSpace`.
* `union9XXXf_quarter`: the member `f = 1/4` is `union9XXX`; `union9XXX_le`: every point of `union9XXX` has `z ≤ 5/4`, so the
  member `f = 1/3`, with the corner `(4/3, 1/3, 4/3)`, is not `goldberg9XXX` (`goldberg9XXXf_control`).

For `0 < f < 1/2` the half is Goldberg's 9-XXX, nine faces, 17 edges, 1044-46; at `f = 1/2` the piece has six faces and the half
eight (143-36). These counts are exact computations (`ninexxx_range.py` of the Part V study), not Lean statements.
-/

namespace GoldbergRevisited

open Set

section P5Tri30f

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

variable {f : ℝ}

/-- the linear map from the height-1 frame of Part VII to the frame of `union9XXX` -/
noncomputable def p5fF : Space →ₗ[ℝ] Space := colMap !₂[1, -1, 0] !₂[sq3 / 3, sq3 / 3, -(2 * sq3 / 3)] !₂[1, 1, 1]

theorem p5fF_det : LinearMap.det p5fF ≠ 0 := by
  rw [p5fF, det_colMap]
  have e : rdet !₂[1, -1, 0] !₂[sq3 / 3, sq3 / 3, -(2 * sq3 / 3)] !₂[1, 1, 1] = 2 * sq3 := by simp [rdet]; ring
  rw [e]; exact mul_ne_zero two_ne_zero sq3_pos.ne'

noncomputable def p5fE : Space ≃L[ℝ] Space := (LinearMap.equivOfDetNeZero p5fF p5fF_det).toContinuousLinearEquiv

theorem p5fE_apply (z : Space) :
    p5fE z = !₂[z 0 + sq3 / 3 * z 1 + z 2, -z 0 + sq3 / 3 * z 1 + z 2, -(2 * sq3 / 3) * z 1 + z 2] := by
  show p5fF z = _
  ext i; fin_cases i <;> simp [p5fF, colMap] <;> ring

/-- the eleven corners of `union9XXXf f`, in the order of its definition -/
noncomputable def p5fV (f : ℝ) : Fin 11 → Space := ![!₂[0, 0, 0], !₂[1, -1, 0], !₂[0, -1, 1], !₂[2 - 2 * f, f, 1 + f],
  !₂[-2, -2, -2], !₂[-1, -3, -2], !₂[-2, -3, -1], !₂[-2 - 2 * f, f - 4, f - 3], !₂[-f, 2 * f - 2, -1 - f],
  !₂[2 * f - 2, -f - 1, -f], !₂[-f, -2 - f, 2 * f - 1]]

theorem union9XXXf_eq (f : ℝ) : Enneahedra.union9XXXf f = convexHull ℝ (Set.range (p5fV f)) := by
  simp only [Enneahedra.union9XXXf, p5fV, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]

theorem p5f_range_eq {n m : ℕ} (A : Fin n → Space) (B : Fin m → Space) (h1 : ∀ i, ∃ j, A i = B j)
    (h2 : ∀ j, ∃ i, A i = B j) : Set.range A = Set.range B := by
  ext v; constructor
  · rintro ⟨i, rfl⟩; obtain ⟨j, hj⟩ := h1 i; exact ⟨j, hj.symm⟩
  · rintro ⟨j, rfl⟩; obtain ⟨i, hi⟩ := h2 j; exact ⟨i, hi⟩

set_option maxHeartbeats 8000000 in
/-- `p5fE` carries the fourteen corners of `mxK f 0` onto the eleven corners of `union9XXXf f` -/
theorem p5f_corners (f : ℝ) : Set.range (fun i => p5fE (mxV f 0 i)) = Set.range (p5fV f) := by
  refine p5f_range_eq _ _ ?_ ?_
  · intro i; fin_cases i
    · exact ⟨0, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨1, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨2, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨8, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨9, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨10, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨3, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨4, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨5, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨6, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨8, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨9, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨10, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨7, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
  · intro j; fin_cases j
    · exact ⟨0, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨1, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨2, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨6, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨7, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨8, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨9, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨13, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨3, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨4, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩
    · exact ⟨5, by rw [p5fE_apply]; ext c; fin_cases c <;> simp [mxV, p5fV] <;> mxr⟩

/-- **the union of four pieces in the frame of `union9XXX`** -/
theorem p5fE_mxK (f : ℝ) : p5fE '' mxK f 0 = Enneahedra.union9XXXf f := by
  rw [mxK, lin_image_hull, union9XXXf_eq, p5f_corners]

/-- the six rational motions of `P5Tri30.lean` (`p5t30Mots`), in the order of Part VII's `hex6` -/
noncomputable def p5fM : Fin 6 → Fin 3 → Fin 3 → ℝ := ![
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
  ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]],
  ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]],
  ![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]],
  ![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]],
  ![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]]]

theorem p5fM_ortho (k : Fin 6) : OrthoR (p5fM k) := by
  fin_cases k <;> simp [OrthoR, p5fM]

/-- `p5fE` followed by the stretch by `a` along `(1,1,1)` -/
noncomputable def p5fL (a : ℝ) (ha : a ≠ 0) : Space ≃L[ℝ] Space := p5fE.trans (stretchL a ha)

theorem p5fL_apply (a : ℝ) (ha : a ≠ 0) (z : Space) : p5fL a ha z = Octahedra.stretch111 a (p5fE z) := by
  rw [← stretchL_apply a ha]; rfl

set_option maxHeartbeats 4000000 in
/-- **the six motions of Part VII go to the six rational motions** -/
theorem p5f_conj (a : ℝ) (ha : a ≠ 0) (k : Fin 6) (z : Space) :
    isoR (p5fM k) (p5fM_ortho k) 0 (p5fL a ha z) = p5fL a ha (hex6 k z) := by
  rw [p5fL_apply, p5fL_apply, isoR_apply, zero_add]
  fin_cases k
  · simp only [hex6, Fin.zero_eta, Matrix.cons_val_zero]; rw [tr0_apply]
    ext i; fin_cases i <;> simp [matL_apply, p5fM, p5fE_apply, Octahedra.stretch111] <;> mxr
  · simp only [hex6, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [tr1_apply]
    ext i; fin_cases i <;> simp [matL_apply, p5fM, p5fE_apply, Octahedra.stretch111] <;> mxr
  · simp only [hex6]; rw [show (![tr0, tr1, tr2, tr3, tr4, tr5] : Fin 6 → _) ⟨2, by decide⟩ = tr2 from rfl, tr2_apply]
    ext i; fin_cases i <;> simp [matL_apply, p5fM, p5fE_apply, Octahedra.stretch111] <;> mxr
  · simp only [hex6]; rw [show (![tr0, tr1, tr2, tr3, tr4, tr5] : Fin 6 → _) ⟨3, by decide⟩ = tr3 from rfl, tr3_apply]
    ext i; fin_cases i <;> simp [matL_apply, p5fM, p5fE_apply, Octahedra.stretch111] <;> mxr
  · simp only [hex6]; rw [show (![tr0, tr1, tr2, tr3, tr4, tr5] : Fin 6 → _) ⟨4, by decide⟩ = tr4 from rfl, tr4_apply]
    ext i; fin_cases i <;> simp [matL_apply, p5fM, p5fE_apply, Octahedra.stretch111] <;> mxr
  · simp only [hex6]; rw [show (![tr0, tr1, tr2, tr3, tr4, tr5] : Fin 6 → _) ⟨5, by decide⟩ = tr5 from rfl, tr5_apply]
    ext i; fin_cases i <;> simp [matL_apply, p5fM, p5fE_apply, Octahedra.stretch111] <;> mxr

/-- **the union of four 7-XXIX of every pinwheel fraction `0 < f ≤ 1/2` and every height fills space** -/
theorem union9XXXf_stretch_fillsSpace (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) {a : ℝ} (ha : 0 < a) :
    FillsSpace (Octahedra.stretch111 a '' Enneahedra.union9XXXf f) := by
  have e : Octahedra.stretch111 a '' Enneahedra.union9XXXf f = p5fL a ha.ne' '' mxK f 0 := by
    rw [← p5fE_mxK, image_image]
    exact image_congr fun z _ => (p5fL_apply a ha.ne' z).symm
  rw [e]
  refine ⟨_, fun p : Fin 6 × (Fin 3 → ℤ) => (isoR (p5fM p.1) (p5fM_ortho p.1) 0).trans
      (AffineIsometryEquiv.constVAdd ℝ Space (p5fL a ha.ne' (latR (mxB 0) p.2))),
    tiles_map (p5fL a ha.ne') (fun p z => ?_) (mxK_isTiling hf0 hf1 le_rfl)⟩
  simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add,
    map_add, p5f_conj]

set_option maxHeartbeats 4000000 in
/-- the half-turn of `P5Tri30.lean` permutes the corners of `union9XXXf f` -/
theorem p5t30S_subf (f : ℝ) : p5t30S '' Enneahedra.union9XXXf f ⊆ Enneahedra.union9XXXf f := by
  rw [union9XXXf_eq]
  rintro _ ⟨z, hz, rfl⟩
  refine maps_hull p5t30S (p5fV f) (fun i => ?_) z hz
  fin_cases i
  · exact ⟨6, by rw [p5t30S_apply]; ext c; fin_cases c <;> simp [p5fV] <;> ring⟩
  · exact ⟨5, by rw [p5t30S_apply]; ext c; fin_cases c <;> simp [p5fV] <;> ring⟩
  · exact ⟨4, by rw [p5t30S_apply]; ext c; fin_cases c <;> simp [p5fV] <;> ring⟩
  · exact ⟨7, by rw [p5t30S_apply]; ext c; fin_cases c <;> simp [p5fV] <;> ring⟩
  · exact ⟨2, by rw [p5t30S_apply]; ext c; fin_cases c <;> simp [p5fV] <;> ring⟩
  · exact ⟨1, by rw [p5t30S_apply]; ext c; fin_cases c <;> simp [p5fV] <;> ring⟩
  · exact ⟨0, by rw [p5t30S_apply]; ext c; fin_cases c <;> simp [p5fV] <;> ring⟩
  · exact ⟨3, by rw [p5t30S_apply]; ext c; fin_cases c <;> simp [p5fV] <;> ring⟩
  · exact ⟨10, by rw [p5t30S_apply]; ext c; fin_cases c <;> simp [p5fV] <;> ring⟩
  · exact ⟨9, by rw [p5t30S_apply]; ext c; fin_cases c <;> simp [p5fV] <;> ring⟩
  · exact ⟨8, by rw [p5t30S_apply]; ext c; fin_cases c <;> simp [p5fV] <;> ring⟩

/-- **9-XXX of every pinwheel fraction `0 < f ≤ 1/2` and every height fills space**: the half of the union by the plane
`-x - 4y + 2z = 6` through its 2-fold axis, stretched by `a > 0` along the axis of the prism (Goldberg's 9-XXX for `f < 1/2`) -/
theorem goldberg9XXXf_stretch_fillsSpace (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) {a : ℝ} (ha : 0 < a) :
    FillsSpace (Octahedra.stretch111 a '' Enneahedra.goldberg9XXXf f) := by
  have ha' : a ≠ 0 := ha.ne'
  let N : Space := !₂[(-1) + (a⁻¹ - 1) * (-1), (-4) + (a⁻¹ - 1) * (-1), 2 + (a⁻¹ - 1) * (-1)]
  let σ : Space ≃ᵃⁱ[ℝ] Space := isoR p5t30M p5t30M_ortho (Octahedra.stretch111 a !₂[(-2), (-3), (-1)])
  have hin : ∀ y : Space, inner ℝ N (Octahedra.stretch111 a y) = inner ℝ (!₂[(-1), (-4), 2] : Space) y := by
    intro y; simp [inner3, N, Octahedra.stretch111]; field_simp; ring
  have hconj : ∀ y : Space, σ (Octahedra.stretch111 a y) = Octahedra.stretch111 a (p5t30S y) := by
    intro y; rw [p5t30S_apply]; ext i; fin_cases i <;> simp [σ, isoR_coord, p5t30M, Octahedra.stretch111] <;> ring
  have hsurj : ∀ z : Space, ∃ y, Octahedra.stretch111 a y = z := fun z =>
    ⟨(stretchL a ha').symm z, by rw [← stretchL_apply a ha']; simp⟩
  have hset : Octahedra.stretch111 a '' Enneahedra.goldberg9XXXf f =
      (Octahedra.stretch111 a '' Enneahedra.union9XXXf f) ∩ {z | inner ℝ N z ≤ 6} := by
    ext z; constructor
    · rintro ⟨y, ⟨hy, hy2⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by simp only [mem_ofPred_eq] at hy2 ⊢; rw [hin]; exact hy2⟩
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      exact ⟨y, ⟨hy, by simp only [mem_ofPred_eq] at hz ⊢; rw [hin] at hz; exact hz⟩, rfl⟩
  rw [hset]
  have hU : IsCompact (Enneahedra.union9XXXf f) := by
    rw [union9XXXf_eq]; exact (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)
  have hUv : Convex ℝ (Enneahedra.union9XXXf f) := by rw [union9XXXf_eq]; exact convex_convexHull ℝ _
  have hσσ : ∀ z, σ (σ z) = z := by
    intro z; obtain ⟨y, rfl⟩ := hsurj z; rw [hconj, hconj, p5t30S_invol]
  refine fillsSpace_half (union9XXXf_stretch_fillsSpace hf0 hf1 ha)
    (by rw [stretchL_coe a ha']; exact hU.image (stretchL a ha').continuous)
    (by rw [stretchL_coe a ha']; exact hUv.is_linear_image (stretchL a ha').toLinearEquiv.toLinearMap.isLinear)
    σ ?_ hσσ ?_ 6 ?_
  · rw [image_image]
    have : (fun y => σ (Octahedra.stretch111 a y)) = fun y => Octahedra.stretch111 a (p5t30S y) := funext hconj
    rw [this, ← image_image (Octahedra.stretch111 a) p5t30S, image_eq_of_invol p5t30S_invol (p5t30S_subf f)]
  · intro h
    have h0 : N 0 = 0 := by rw [h]; rfl
    have h1 : N 1 = 0 := by rw [h]; rfl
    simp [N] at h0 h1; linarith
  · intro z; obtain ⟨y, rfl⟩ := hsurj z
    rw [hconj, hin, hin, p5t30S_apply]; simp [inner3]; ring

/-- the eleven corners of `union9XXX`, in the order of its definition -/
noncomputable def p5qV : Fin 11 → Space := ![!₂[(-5/2), (-15/4), (-11/4)], !₂[(-2), (-3), (-1)], !₂[(-2), (-2), (-2)],
  !₂[(-3/2), (-5/4), (-1/4)], !₂[(-1), (-3), (-2)], !₂[(-1/4), (-9/4), (-1/2)], !₂[(-1/4), (-3/2), (-5/4)], !₂[0, (-1), 1],
  !₂[0, 0, 0], !₂[1, (-1), 0], !₂[(3/2), (1/4), (5/4)]]

theorem union9XXX_eq : Enneahedra.union9XXX = convexHull ℝ (Set.range p5qV) := by
  simp only [Enneahedra.union9XXX, p5qV, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]

set_option maxHeartbeats 4000000 in
/-- **positive twin**: the member `f = 1/4` is the union of `P5Tri30.lean` -/
theorem union9XXXf_quarter : Enneahedra.union9XXXf (1 / 4) = Enneahedra.union9XXX := by
  rw [union9XXXf_eq, union9XXX_eq]
  congr 1
  refine p5f_range_eq _ _ (fun i => ?_) (fun j => ?_)
  · fin_cases i
    · exact ⟨8, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨9, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨7, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨10, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨2, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨4, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨1, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨0, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨6, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨3, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨5, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
  · fin_cases j
    · exact ⟨7, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨6, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨4, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨9, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨5, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨10, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨8, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨2, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨0, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨1, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩
    · exact ⟨3, by ext c; fin_cases c <;> simp [p5fV, p5qV] <;> norm_num⟩

/-- **positive twin**: 9-XXX of fraction `1/4` is `goldberg9XXX` -/
theorem goldberg9XXXf_quarter : Enneahedra.goldberg9XXXf (1 / 4) = Enneahedra.goldberg9XXX := by
  rw [Enneahedra.goldberg9XXXf, union9XXXf_quarter]; rfl

/-- every point of `union9XXX` has `z ≤ 5/4` -/
theorem union9XXX_le : Enneahedra.union9XXX ⊆ {z : Space | z 2 ≤ 5 / 4} := by
  rw [union9XXX_eq]
  refine convexHull_min ?_ ?_
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [p5qV] <;> norm_num
  · exact convex_halfSpace_le (f := fun z : Space => z 2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _

/-- **control (must fail)**: 9-XXX of fraction `1/3` is not `goldberg9XXX`: its corner `(4/3, 1/3, 4/3)` lies above `z = 5/4` -/
theorem goldberg9XXXf_control : Enneahedra.goldberg9XXXf (1 / 3) ≠ Enneahedra.goldberg9XXX := by
  intro h
  have hm : p5fV (1 / 3) 3 ∈ Enneahedra.goldberg9XXXf (1 / 3) := by
    refine ⟨?_, ?_⟩
    · rw [union9XXXf_eq]; exact subset_convexHull ℝ _ ⟨3, rfl⟩
    · simp only [mem_ofPred_eq, inner3]; simp [p5fV]; norm_num
  rw [h] at hm
  have h2 := union9XXX_le hm.1
  simp [p5fV] at h2; norm_num at h2

end P5Tri30f

end GoldbergRevisited
