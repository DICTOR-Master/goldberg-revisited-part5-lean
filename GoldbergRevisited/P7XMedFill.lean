module

public import GoldbergRevisited.P7XMedCut

@[expose] public section

/-!
# 12-X and 12-X-0 on the median (Part VII): the union tiles space

Vendored for Part V from the Part VII entry (goldberg-revisited-part7-lean, branch `v2-twelve-x`, commit 459fe6e; DICTO with Claude
Code): the first part of that module (through `mxK_isTiling`), declarations and proofs unchanged (the `open` line without `Dodecahedra`); the frame of the statements of
Part VII (`mx_stmt` and after) is not carried, as Part V does not use it.

* `mx_group_eq`: the six motions `hex6 k` of the piece in its prism, applied to the four pieces `quadMots j` of the union,
  give pieces of the mirrored-layer tiling (`P7XMedTile.lean`): `hex6 k ∘ quadMots j = τ ∘ quadMots j ∘ hex6 (mxPi k j)`, with
  `τ` the lattice translation `mxDel k j`; for each `j` the map `k ↦ mxPi k j` is a permutation. So the 24 pieces of the box
  fall into six groups of four, each group a copy `hex6 k '' mxK` of the union, and the union tiles space
  (`mxK_isTiling`; `isTiling_of_groups`, `P7XMedGen.lean`). The table is from `studies/2026-12-27-goldberg-part7-dodecahedra`
  (exact arithmetic in `ℚ(√3)`); Lean checks every entry.
-/

namespace GoldbergRevisited

open Set MeasureTheory

section P7XMedFill

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

variable {f g : ℝ}

/-- the hexad index of the member `j` of the group `k` -/
def mxPi : Fin 6 → Fin 4 → Fin 6 :=
  ![![0, 0, 0, 0], ![1, 1, 2, 2], ![2, 2, 1, 1], ![3, 3, 5, 5], ![4, 4, 4, 4], ![5, 5, 3, 3]]

/-- the lattice translation of the member `j` of the group `k` -/
def mxDel : Fin 6 → Fin 4 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 1, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![-1, 0, 0], ![-1, 0, 0]],
    ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1]],
    ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0], ![0, 0, 1]],
    ![![0, 0, 0], ![0, 0, 1], ![-1, 0, 0], ![-1, 0, 1]]]

theorem mxPi_inj : ∀ j k k', mxPi k j = mxPi k' j → k = k' := by decide
theorem mxPi_surj : ∀ j p, ∃ k, mxPi k j = p := by decide

set_option maxHeartbeats 16000000 in
/-- **the grouping table**: `hex6 k ∘ quadMots j = τ_(mxDel k j) ∘ quadMots j ∘ hex6 (mxPi k j)` -/
theorem mx_group_eq (k : Fin 6) (j : Fin 4) (z : Space) :
    hex6 k (quadMots (mxS1 g) mxS2 j z) =
      latR (mxB g) (mxDel k j) + quadMots (mxS1 g) mxS2 j (hex6 (mxPi k j) z) := by
  fin_cases k <;> fin_cases j <;> ext c <;> fin_cases c <;>
    simp [hex6, mxPi, mxDel, quadMots, tr0_apply, tr1_apply, tr2_apply, tr3_apply, tr4_apply, tr5_apply, mxS1_apply,
      mxS2_apply, latR_mxB] <;> mxr

theorem latR_add' (b : Fin 3 → Space) (x y : Fin 3 → ℤ) : latR b (x + y) = latR b x + latR b y := by
  simp only [latR, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

/-- the grouping map: the member `j` of the group `(k, x)` is the piece `((j, mxPi k j), x + mxDel k j)` -/
def mxE (p : (Fin 6 × (Fin 3 → ℤ)) × Fin 4) : (Fin 4 × Fin 6) × (Fin 3 → ℤ) :=
  ((p.2, mxPi p.1.1 p.2), p.1.2 + mxDel p.1.1 p.2)

theorem mxE_bijective : Function.Bijective mxE := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨k, x⟩, j⟩ ⟨⟨k', x'⟩, j'⟩ h
    simp only [mxE, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h2⟩, h3⟩ := h
    have hk := mxPi_inj j k k' h2
    subst hk
    have : x = x' := by simpa using h3
    rw [this]
  · rintro ⟨⟨j, p⟩, y⟩
    obtain ⟨k, hk⟩ := mxPi_surj j p
    exact ⟨((k, y - mxDel k j), j), by simp [mxE, hk]⟩

theorem pin3_sub_mxK (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) : pin3 f g ⊆ mxK f g := by
  rw [(mx_union hf0 hf1 hg).1]
  refine subset_iUnion_of_subset 0 ?_
  intro z hz
  exact ⟨z, hz, rfl⟩

theorem mxK_body (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) : IsConvexBody (mxK f g) := by
  refine ⟨(Set.finite_range _).isCompact_convexHull (𝕜 := ℝ), convex_convexHull ℝ _, ?_⟩
  obtain ⟨⟨_, _, hint⟩, _⟩ := mx_isTiling hf0.le (by linarith : 0 ≤ 1 - 2 * f) hg
  exact hint.mono (interior_mono (pin3_sub_mxK hf0 hf1 hg))

/-- **the union of four pieces tiles space** (height 1): the six copies `hex6 k '' mxK` and their lattice translates -/
theorem mxK_isTiling (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) :
    IsTiling (mxK f g) (fun p : Fin 6 × (Fin 3 → ℤ) =>
      (hex6 p.1).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR (mxB g) p.2))) := by
  refine isTiling_of_groups mxE mxE_bijective 0 (mxK_body hf0 hf1 hg) ?_
    (mx_isTiling hf0.le (by linarith : 0 ≤ 1 - 2 * f) hg)
  rintro ⟨k, x⟩
  rw [(mx_union hf0 hf1 hg).1, image_iUnion]
  refine iUnion_congr fun j => ?_
  rw [image_image]
  refine image_congr fun z _ => ?_
  simp only [mxE, mxG, AffineIsometryEquiv.coe_trans, Function.comp_apply, AffineIsometryEquiv.coe_constVAdd,
    vadd_eq_add, mx_group_eq, latR_add']
  abel

end P7XMedFill

end GoldbergRevisited
