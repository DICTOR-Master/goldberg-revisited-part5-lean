module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.Split
public import GoldbergRevisited.P5Ennea  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg Revisited, Part V: the stretch along `(1,1,1)` of a certified tiling

9-XVII, 9-XVIII and the union behind 9-XXX are pieces of the equilateral triangular prism, given with the axis of the prism
along `(1,1,1)` (modules `P5Tri17`, `P5Tri18`, `P5Tri30`). The members of other heights are the images of the given member
under the stretch `Octahedra.stretch111 a` along the axis (the stretch of Part IV's 8-V and of 9-II). The six motions of the certificates (the turns by 120 degrees about the
axis and the half-turns about the 2-fold axes perpendicular to it) commute with the stretch, so the stretched copies are
again isometric copies of the stretched piece:

* `IsTiling.image_linear`: a tiling goes to a tiling under an invertible linear map that carries every copy to an
  isometric copy;
* `Cert.fillsSpace_image`: the linear image of the piece of a checked certificate fills space, when the linear map commutes
  with the linear parts of the motions.

DICTO, with Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set

section P5Stretch

/-- the matrix of the stretch -/
noncomputable def stM (a : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1 + (a - 1) / 3, (a - 1) / 3, (a - 1) / 3], ![(a - 1) / 3, 1 + (a - 1) / 3, (a - 1) / 3],
    ![(a - 1) / 3, (a - 1) / 3, 1 + (a - 1) / 3]]

/-- the stretch as a continuous linear equivalence (`a ≠ 0`) -/
noncomputable def stretchL (a : ℝ) (ha : a ≠ 0) : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofLinearMap (matL (stM a)) (matL (stM a⁻¹))
    (by apply LinearMap.ext; intro z; ext i; fin_cases i <;> simp [matL_apply, stM] <;> field_simp <;> ring)
    (by apply LinearMap.ext; intro z; ext i; fin_cases i <;> simp [matL_apply, stM] <;> field_simp <;> ring)).toContinuousLinearEquiv

theorem stretchL_apply (a : ℝ) (ha : a ≠ 0) (z : Space) : stretchL a ha z = Octahedra.stretch111 a z := by
  ext i; fin_cases i <;> simp [stretchL, matL_apply, stM, Octahedra.stretch111] <;> ring

theorem stretchL_coe (a : ℝ) (ha : a ≠ 0) : Octahedra.stretch111 a = ⇑(stretchL a ha) :=
  funext fun z => (stretchL_apply a ha z).symm

/-- **a tiling goes to a tiling under an invertible linear map that carries every copy to an isometric copy** -/
theorem IsTiling.image_linear {ι : Type} {P : Set Space} {g : ι → Space ≃ᵃⁱ[ℝ] Space} (h : IsTiling P g)
    (e : Space ≃L[ℝ] Space) (g' : ι → Space ≃ᵃⁱ[ℝ] Space) (hc : ∀ i z, g' i (e z) = e (g i z)) :
    IsTiling (e '' P) g' := by
  have him : ∀ i, g' i '' (e '' P) = e '' (g i '' P) := fun i => by
    rw [image_image, image_image]; exact image_congr fun z _ => hc i z
  have hint : ∀ A : Set Space, interior (e '' A) = e '' interior A := fun A =>
    (e.toHomeomorph.image_interior A).symm
  obtain ⟨⟨hk, hv, hi⟩, hcnt, hcov, hdis, hlf⟩ := h
  refine ⟨⟨hk.image e.continuous, hv.is_linear_image e.toLinearEquiv.toLinearMap.isLinear, ?_⟩, hcnt, ?_, ?_, ?_⟩
  · rw [hint]; exact hi.image _
  · simp only [him]; rw [← image_iUnion, hcov, image_univ]; exact e.surjective.range_eq
  · intro i j hij
    simp only [him, hint]
    exact (disjoint_image_iff e.injective).mpr (hdis hij)
  · intro B hB
    have hB' : Bornology.IsBounded (e.symm '' B) := (e.symm : Space →L[ℝ] Space).lipschitzWith.isBounded_image hB
    refine (hlf _ hB').subset ?_
    rintro i ⟨w, hw, hwB⟩
    rw [him] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    exact ⟨y, hy, e y, hwB, by simp⟩

/-- **the linear image of the piece of a checked certificate fills space**, when the linear map commutes with the linear
parts of the motions of the certificate (the copies then go to isometric copies) -/
theorem Cert.fillsSpace_image (c : Cert) (h : c.check = true) (e : Space ≃L[ℝ] Space)
    (hc : ∀ (k : Fin c.m) (z : Space), (c.mot k).linR (e z) = e ((c.mot k).linR z)) : FillsSpace (e '' c.piece) :=
  ⟨_, fun p : Fin c.m × (Fin 3 → ℤ) => ((c.mot p.1).liso (c.ortho_of h p.1)).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ Space (e (toSp (c.mot p.1).t + c.lat p.2))),
    (c.tiles h).image_linear e _ (fun p z => by
      show e (toSp (c.mot p.1).t + c.lat p.2) + (c.mot p.1).linR (e z) = e ((toSp (c.mot p.1).t + c.lat p.2) + (c.mot p.1).linR z)
      rw [hc, ← map_add])⟩

end P5Stretch

end GoldbergRevisited
