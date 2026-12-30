module

public import GoldbergRevisited.P7XMedTile

@[expose] public section

/-!
# 12-X and 12-X-0 on the median (Part VII): the union of the four hulls is the hull of its corners

Vendored for Part V from the Part VII entry (goldberg-revisited-part7-lean, branch `v2-twelve-x`, commit 459fe6e; DICTO with Claude
Code): declarations and proofs unchanged, only the import lines adapted to this repository.

Height-1 frame of Part IV's piece `pin3 f g` (`0 < f ≤ 1/2`, `g ≥ 0`). `mxV f g` are the fourteen corners of the union
(`mxK f g` is their hull): the centre `O` of the triangle, its corner `V = (1, 0)` and the mirror image `O'` of `O` in the side
plane, at height 0; the pinwheel points `A₁`, `A₂` and the mirror image `B` of `A₁`, at height `-1`; the top `T` of the piece
at height 1; and their mirror images in the base plane `z = -1 - g` (for `g = 0` the three points at height `-1` are their
own images). Two cuts by the mirror planes (`hull_cut_mirror`, `P7XMedGen.lean`: no weights at the crossing points) give the
quadrant `mxK ∩ {z ≥ -1 - g} ∩ {x - √3 y ≤ 1}` as the hull of the nine corners of the piece (`mx_quadrant`), so `mxK` is the
union of the piece, its two mirror images and their common half-turn image, with pairwise disjoint interiors (`mx_union`;
`quad_union`, `quad_disjoint`, `P7Type3.lean`). The feet that need weights: on the base plane the foot of `T`
(`f O + (1 - 2f) V + f O'`); on the side plane `(A₂ + T)/2` and three points of the segment `A₂ V` or of the triangle
`A₂ V V'`, with weights rational in `f` and `g`.
-/

namespace GoldbergRevisited

open Set MeasureTheory

section P7XMedCut

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- an equation in `ℚ(√3)`: `ring`, or `ring` after `√3² = 3` -/
macro "mxr" : tactic => `(tactic| first | ring1 | (ring_nf; simp only [sq3_sq]; ring1))

variable {f g : ℝ}

/-- the fourteen corners of the union (height-1 frame) -/
noncomputable def mxV (f g : ℝ) : Fin 14 → Space := ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[1 / 2, -sq3 / 2, 0],
  !₂[1 - 3 * f / 2, sq3 * f / 2, -1], !₂[3 * f / 2 - 1 / 2, sq3 * f / 2 - sq3 / 2, -1], !₂[1, -(sq3 * f), -1],
  !₂[1 - 3 * f / 2, -(sq3 * f / 2), 1],
  !₂[0, 0, -2 - 2 * g], !₂[1, 0, -2 - 2 * g], !₂[1 / 2, -sq3 / 2, -2 - 2 * g],
  !₂[1 - 3 * f / 2, sq3 * f / 2, -1 - 2 * g], !₂[3 * f / 2 - 1 / 2, sq3 * f / 2 - sq3 / 2, -1 - 2 * g],
  !₂[1, -(sq3 * f), -1 - 2 * g], !₂[1 - 3 * f / 2, -(sq3 * f / 2), -3 - 2 * g]]

/-- the corners of the upper half: the seven upper corners and the six feet on the base plane -/
noncomputable def mxJ (f g : ℝ) : Fin 13 → Space := ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[1 / 2, -sq3 / 2, 0],
  !₂[1 - 3 * f / 2, sq3 * f / 2, -1], !₂[3 * f / 2 - 1 / 2, sq3 * f / 2 - sq3 / 2, -1], !₂[1, -(sq3 * f), -1],
  !₂[1 - 3 * f / 2, -(sq3 * f / 2), 1],
  !₂[0, 0, -1 - g], !₂[1, 0, -1 - g], !₂[1 / 2, -sq3 / 2, -1 - g],
  !₂[1 - 3 * f / 2, sq3 * f / 2, -1 - g], !₂[3 * f / 2 - 1 / 2, sq3 * f / 2 - sq3 / 2, -1 - g], !₂[1, -(sq3 * f), -1 - g]]

/-- the nine corners of Part IV's piece, in the order of `pin3Pts` -/
noncomputable def mxU (f g : ℝ) : Fin 9 → Space :=
  ![!₂[1 - 3*f/2, sq3*f/2, -1], !₂[3*f/2 - 1/2, sq3*f/2 - sq3/2, -1], !₂[0, 0, 0], !₂[1, 0, 0], !₂[1 - 3*f/2, -sq3*f/2, 1],
    !₂[1, 0, -g - 1], !₂[1 - 3*f/2, sq3*f/2, -g - 1], !₂[3*f/2 - 1/2, sq3*f/2 - sq3/2, -g - 1], !₂[0, 0, -g - 1]]

/-- **the union of the four pieces** (height-1 frame) -/
noncomputable def mxK (f g : ℝ) : Set Space := convexHull ℝ (Set.range (mxV f g))

/-- the normal of the base plane -/
noncomputable def mxN1 : Space := !₂[0, 0, -1]
/-- the normal of the side plane -/
noncomputable def mxN2 : Space := !₂[1, -sq3, 0]

theorem mxU_range : Set.range (mxU f g) = pin3Pts f g := by
  simp only [mxU, pin3Pts, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]

theorem mxU_hull : convexHull ℝ (Set.range (mxU f g)) = pin3 f g := by rw [mxU_range, pin3]

/-- `hull_cut_mirror` with the values of the linear form and of `n · n` given -/
theorem hull_cut_mirror' {n m : ℕ} (V : Fin n → Space) (U : Fin m → Space) (nr : Space) (d N : ℝ) (l : Fin n → ℝ)
    (lU : Fin m → ℝ) (below : Fin n → Bool) (hN : lin3 nr nr = N) (hl : ∀ i, lin3 nr (V i) = l i)
    (hlU : ∀ k, lin3 nr (U k) = lU k)
    (hb : ∀ i, below i = true → l i ≤ d) (ha : ∀ i, below i = false → d < l i)
    (hU : ∀ k, U k ∈ convexHull ℝ (Set.range V) ∧ lU k ≤ d)
    (hkeep : ∀ i, below i = true → V i ∈ convexHull ℝ (Set.range U))
    (hfoot : ∀ i, below i = true → V i + ((d - l i) / N) • nr ∈ convexHull ℝ (Set.range U))
    (hrefl : ∀ j, below j = false → ∃ i, below i = true ∧ V j = V i + (2 * (d - l i) / N) • nr) :
    convexHull ℝ (Set.range V) ∩ {z | lin3 nr z ≤ d} = convexHull ℝ (Set.range U) :=
  hull_cut_mirror V U nr d below (fun i h => (hl i).symm ▸ hb i h) (fun i h => (hl i).symm ▸ ha i h)
    (fun k => ⟨(hU k).1, (hlU k).symm ▸ (hU k).2⟩) hkeep (fun i h => by rw [hl i, hN]; exact hfoot i h)
    (fun j h => by obtain ⟨i, hi, e⟩ := hrefl j h; exact ⟨i, hi, by rw [hl i, hN]; exact e⟩)

set_option maxHeartbeats 8000000 in
/-- the cut by the base plane, `g > 0`: 14 corners to 13 -/
theorem mx_cut1_pos (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hg : 0 < g) :
    convexHull ℝ (Set.range (mxV f g)) ∩ {z | lin3 mxN1 z ≤ 1 + g} = convexHull ℝ (Set.range (mxJ f g)) := by
  refine hull_cut_mirror' (mxV f g) (mxJ f g) mxN1 (1 + g) 1
    ![0, 0, 0, 1, 1, 1, -1, 2 + 2 * g, 2 + 2 * g, 2 + 2 * g, 1 + 2 * g, 1 + 2 * g, 1 + 2 * g, 3 + 2 * g]
    ![0, 0, 0, 1, 1, 1, -1, 1 + g, 1 + g, 1 + g, 1 + g, 1 + g, 1 + g]
    ![true, true, true, true, true, true, true, false, false, false, false, false, false, false]
    (by simp [mxN1, lin3_apply]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp [mxV, mxN1, lin3_apply] <;> ring
  · intro k; fin_cases k <;> simp [mxJ, mxN1, lin3_apply] <;> ring
  · intro i hi; fin_cases i <;> simp at hi <;> (try norm_num) <;> linarith
  · intro i hi; fin_cases i <;> simp at hi <;> (try norm_num) <;> linarith
  · intro k; fin_cases k
    · exact ⟨subset_convexHull ℝ _ ⟨0, by simp [mxV, mxJ]⟩, by norm_num <;> linarith⟩
    · exact ⟨subset_convexHull ℝ _ ⟨1, by simp [mxV, mxJ]⟩, by norm_num <;> linarith⟩
    · exact ⟨subset_convexHull ℝ _ ⟨2, by simp [mxV, mxJ]⟩, by norm_num <;> linarith⟩
    · exact ⟨subset_convexHull ℝ _ ⟨3, by simp [mxV, mxJ]⟩, by norm_num <;> linarith⟩
    · exact ⟨subset_convexHull ℝ _ ⟨4, by simp [mxV, mxJ]⟩, by norm_num <;> linarith⟩
    · exact ⟨subset_convexHull ℝ _ ⟨5, by simp [mxV, mxJ]⟩, by norm_num <;> linarith⟩
    · exact ⟨subset_convexHull ℝ _ ⟨6, by simp [mxV, mxJ]⟩, by norm_num <;> linarith⟩
    · exact ⟨mem_hull_two (mxV f g) 0 7 (1 / 2) (by norm_num) (by norm_num) (by ext c; fin_cases c <;> simp [mxV, mxJ] <;> ring), by norm_num⟩
    · exact ⟨mem_hull_two (mxV f g) 1 8 (1 / 2) (by norm_num) (by norm_num) (by ext c; fin_cases c <;> simp [mxV, mxJ] <;> ring), by norm_num⟩
    · exact ⟨mem_hull_two (mxV f g) 2 9 (1 / 2) (by norm_num) (by norm_num) (by ext c; fin_cases c <;> simp [mxV, mxJ] <;> ring), by norm_num⟩
    · exact ⟨mem_hull_two (mxV f g) 3 10 (1 / 2) (by norm_num) (by norm_num) (by ext c; fin_cases c <;> simp [mxV, mxJ] <;> ring), by norm_num⟩
    · exact ⟨mem_hull_two (mxV f g) 4 11 (1 / 2) (by norm_num) (by norm_num) (by ext c; fin_cases c <;> simp [mxV, mxJ] <;> ring), by norm_num⟩
    · exact ⟨mem_hull_two (mxV f g) 5 12 (1 / 2) (by norm_num) (by norm_num) (by ext c; fin_cases c <;> simp [mxV, mxJ] <;> ring), by norm_num⟩
  · intro i hi; fin_cases i
    · exact subset_convexHull ℝ _ ⟨0, by simp [mxV, mxJ]⟩
    · exact subset_convexHull ℝ _ ⟨1, by simp [mxV, mxJ]⟩
    · exact subset_convexHull ℝ _ ⟨2, by simp [mxV, mxJ]⟩
    · exact subset_convexHull ℝ _ ⟨3, by simp [mxV, mxJ]⟩
    · exact subset_convexHull ℝ _ ⟨4, by simp [mxV, mxJ]⟩
    · exact subset_convexHull ℝ _ ⟨5, by simp [mxV, mxJ]⟩
    · exact subset_convexHull ℝ _ ⟨6, by simp [mxV, mxJ]⟩
    all_goals simp at hi
  · intro i hi; fin_cases i
    · exact subset_convexHull ℝ _ ⟨7, by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1] <;> ring⟩
    · exact subset_convexHull ℝ _ ⟨8, by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1] <;> ring⟩
    · exact subset_convexHull ℝ _ ⟨9, by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1] <;> ring⟩
    · exact subset_convexHull ℝ _ ⟨10, by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1] <;> ring⟩
    · exact subset_convexHull ℝ _ ⟨11, by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1] <;> ring⟩
    · exact subset_convexHull ℝ _ ⟨12, by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1] <;> ring⟩
    · exact mem_hull_three (mxJ f g) 7 8 9 f (1 - 2 * f) f hf0 (by linarith) hf0 (by ring)
        (by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1] <;> ring)
    all_goals simp at hi
  · intro j hj; fin_cases j
    · simp at hj
    · simp at hj
    · simp at hj
    · simp at hj
    · simp at hj
    · simp at hj
    · simp at hj
    · exact ⟨0, rfl, by ext c; fin_cases c <;> simp [mxV, mxN1] <;> ring⟩
    · exact ⟨1, rfl, by ext c; fin_cases c <;> simp [mxV, mxN1] <;> ring⟩
    · exact ⟨2, rfl, by ext c; fin_cases c <;> simp [mxV, mxN1] <;> ring⟩
    · exact ⟨3, rfl, by ext c; fin_cases c <;> simp [mxV, mxN1] <;> ring⟩
    · exact ⟨4, rfl, by ext c; fin_cases c <;> simp [mxV, mxN1] <;> ring⟩
    · exact ⟨5, rfl, by ext c; fin_cases c <;> simp [mxV, mxN1] <;> ring⟩
    · exact ⟨6, rfl, by ext c; fin_cases c <;> simp [mxV, mxN1] <;> ring⟩

set_option maxHeartbeats 8000000 in
/-- the cut by the base plane, `g = 0`: the three corners at height `-1` are on the plane -/
theorem mx_cut1_zero (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) :
    convexHull ℝ (Set.range (mxV f 0)) ∩ {z | lin3 mxN1 z ≤ 1 + 0} = convexHull ℝ (Set.range (mxJ f 0)) := by
  refine hull_cut_mirror' (mxV f 0) (mxJ f 0) mxN1 (1 + 0) 1
    ![0, 0, 0, 1, 1, 1, -1, 2, 2, 2, 1, 1, 1, 3]
    ![0, 0, 0, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1]
    ![true, true, true, true, true, true, true, false, false, false, true, true, true, false]
    (by simp [mxN1, lin3_apply]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp [mxV, mxN1, lin3_apply] <;> ring
  · intro k; fin_cases k <;> simp [mxJ, mxN1, lin3_apply] <;> ring
  · intro i hi; fin_cases i <;> simp at hi <;> norm_num
  · intro i hi; fin_cases i <;> simp at hi <;> norm_num
  · intro k; fin_cases k
    · exact ⟨subset_convexHull ℝ _ ⟨0, by simp [mxV, mxJ]⟩, by norm_num⟩
    · exact ⟨subset_convexHull ℝ _ ⟨1, by simp [mxV, mxJ]⟩, by norm_num⟩
    · exact ⟨subset_convexHull ℝ _ ⟨2, by simp [mxV, mxJ]⟩, by norm_num⟩
    · exact ⟨subset_convexHull ℝ _ ⟨3, by simp [mxV, mxJ]⟩, by norm_num⟩
    · exact ⟨subset_convexHull ℝ _ ⟨4, by simp [mxV, mxJ]⟩, by norm_num⟩
    · exact ⟨subset_convexHull ℝ _ ⟨5, by simp [mxV, mxJ]⟩, by norm_num⟩
    · exact ⟨subset_convexHull ℝ _ ⟨6, by simp [mxV, mxJ]⟩, by norm_num⟩
    · exact ⟨mem_hull_two (mxV f 0) 0 7 (1 / 2) (by norm_num) (by norm_num) (by ext c; fin_cases c <;> simp [mxV, mxJ] <;> ring), by norm_num⟩
    · exact ⟨mem_hull_two (mxV f 0) 1 8 (1 / 2) (by norm_num) (by norm_num) (by ext c; fin_cases c <;> simp [mxV, mxJ] <;> ring), by norm_num⟩
    · exact ⟨mem_hull_two (mxV f 0) 2 9 (1 / 2) (by norm_num) (by norm_num) (by ext c; fin_cases c <;> simp [mxV, mxJ] <;> ring), by norm_num⟩
    · exact ⟨subset_convexHull ℝ _ ⟨3, by ext c; fin_cases c <;> simp [mxV, mxJ]⟩, by norm_num⟩
    · exact ⟨subset_convexHull ℝ _ ⟨4, by ext c; fin_cases c <;> simp [mxV, mxJ]⟩, by norm_num⟩
    · exact ⟨subset_convexHull ℝ _ ⟨5, by ext c; fin_cases c <;> simp [mxV, mxJ]⟩, by norm_num⟩
  · intro i hi; fin_cases i
    · exact subset_convexHull ℝ _ ⟨0, by simp [mxV, mxJ]⟩
    · exact subset_convexHull ℝ _ ⟨1, by simp [mxV, mxJ]⟩
    · exact subset_convexHull ℝ _ ⟨2, by simp [mxV, mxJ]⟩
    · exact subset_convexHull ℝ _ ⟨3, by simp [mxV, mxJ]⟩
    · exact subset_convexHull ℝ _ ⟨4, by simp [mxV, mxJ]⟩
    · exact subset_convexHull ℝ _ ⟨5, by simp [mxV, mxJ]⟩
    · exact subset_convexHull ℝ _ ⟨6, by simp [mxV, mxJ]⟩
    · simp at hi
    · simp at hi
    · simp at hi
    · exact subset_convexHull ℝ _ ⟨3, by ext c; fin_cases c <;> simp [mxV, mxJ]⟩
    · exact subset_convexHull ℝ _ ⟨4, by ext c; fin_cases c <;> simp [mxV, mxJ]⟩
    · exact subset_convexHull ℝ _ ⟨5, by ext c; fin_cases c <;> simp [mxV, mxJ]⟩
    · simp at hi
  · intro i hi; fin_cases i
    · exact subset_convexHull ℝ _ ⟨7, by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1] <;> ring⟩
    · exact subset_convexHull ℝ _ ⟨8, by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1] <;> ring⟩
    · exact subset_convexHull ℝ _ ⟨9, by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1] <;> ring⟩
    · exact subset_convexHull ℝ _ ⟨10, by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1] <;> ring⟩
    · exact subset_convexHull ℝ _ ⟨11, by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1] <;> ring⟩
    · exact subset_convexHull ℝ _ ⟨12, by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1] <;> ring⟩
    · exact mem_hull_three (mxJ f 0) 7 8 9 f (1 - 2 * f) f hf0 (by linarith) hf0 (by ring)
        (by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1] <;> ring)
    · simp at hi
    · simp at hi
    · simp at hi
    · exact subset_convexHull ℝ _ ⟨3, by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1]⟩
    · exact subset_convexHull ℝ _ ⟨4, by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1]⟩
    · exact subset_convexHull ℝ _ ⟨5, by ext c; fin_cases c <;> simp [mxV, mxJ, mxN1]⟩
    · simp at hi
  · intro j hj; fin_cases j
    · simp at hj
    · simp at hj
    · simp at hj
    · simp at hj
    · simp at hj
    · simp at hj
    · simp at hj
    · exact ⟨0, rfl, by ext c; fin_cases c <;> simp [mxV, mxN1] <;> ring⟩
    · exact ⟨1, rfl, by ext c; fin_cases c <;> simp [mxV, mxN1] <;> ring⟩
    · exact ⟨2, rfl, by ext c; fin_cases c <;> simp [mxV, mxN1] <;> ring⟩
    · simp at hj
    · simp at hj
    · simp at hj
    · exact ⟨6, rfl, by ext c; fin_cases c <;> simp [mxV, mxN1] <;> ring⟩

/-- **the cut by the base plane** -/
theorem mx_cut1 (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) :
    convexHull ℝ (Set.range (mxV f g)) ∩ {z | lin3 mxN1 z ≤ 1 + g} = convexHull ℝ (Set.range (mxJ f g)) := by
  rcases hg.eq_or_lt with h | h
  · subst h; exact mx_cut1_zero hf0 hf1
  · exact mx_cut1_pos hf0 hf1 h

set_option maxHeartbeats 8000000 in
/-- **the cut by the side plane**: 13 corners to the 9 corners of the piece -/
theorem mx_cut2 (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) :
    convexHull ℝ (Set.range (mxJ f g)) ∩ {z | lin3 mxN2 z ≤ 1} = convexHull ℝ (Set.range (mxU f g)) := by
  have h1f : (0 : ℝ) < 1 - f := by linarith
  have h1g : (0 : ℝ) < 1 + g := by linarith
  have hal : 0 ≤ 1 - f / (2 * (1 - f)) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  refine hull_cut_mirror' (mxJ f g) (mxU f g) mxN2 1 4
    ![0, 1, 2, 1 - 3 * f, 1, 1 + 3 * f, 1, 0, 1, 2, 1 - 3 * f, 1, 1 + 3 * f]
    ![1 - 3 * f, 1, 0, 1, 1, 1, 1 - 3 * f, 1, 0]
    ![true, true, false, true, true, false, true, true, true, false, true, true, false]
    (by simp [mxN2, lin3_apply]; mxr) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp [mxJ, mxN2, lin3_apply] <;> mxr
  · intro k; fin_cases k <;> simp [mxU, mxN2, lin3_apply] <;> mxr
  · intro i hi; fin_cases i <;> simp at hi <;> (try norm_num) <;> linarith
  · intro i hi; fin_cases i <;> simp at hi <;> (try norm_num) <;> linarith
  · intro k; fin_cases k
    · exact ⟨subset_convexHull ℝ _ ⟨3, by ext c; fin_cases c <;> simp [mxJ, mxU] <;> ring⟩, by norm_num; linarith⟩
    · exact ⟨subset_convexHull ℝ _ ⟨4, by ext c; fin_cases c <;> simp [mxJ, mxU] <;> ring⟩, by norm_num⟩
    · exact ⟨subset_convexHull ℝ _ ⟨0, by ext c; fin_cases c <;> simp [mxJ, mxU]⟩, by norm_num⟩
    · exact ⟨subset_convexHull ℝ _ ⟨1, by ext c; fin_cases c <;> simp [mxJ, mxU]⟩, by norm_num⟩
    · exact ⟨subset_convexHull ℝ _ ⟨6, by ext c; fin_cases c <;> simp [mxJ, mxU] <;> ring⟩, by norm_num⟩
    · exact ⟨subset_convexHull ℝ _ ⟨8, by ext c; fin_cases c <;> simp [mxJ, mxU] <;> ring⟩, by norm_num⟩
    · exact ⟨subset_convexHull ℝ _ ⟨10, by ext c; fin_cases c <;> simp [mxJ, mxU] <;> ring⟩, by norm_num; linarith⟩
    · exact ⟨subset_convexHull ℝ _ ⟨11, by ext c; fin_cases c <;> simp [mxJ, mxU] <;> ring⟩, by norm_num⟩
    · exact ⟨subset_convexHull ℝ _ ⟨7, by ext c; fin_cases c <;> simp [mxJ, mxU] <;> ring⟩, by norm_num⟩
  · intro i hi; fin_cases i
    · exact subset_convexHull ℝ _ ⟨2, by ext c; fin_cases c <;> simp [mxJ, mxU]⟩
    · exact subset_convexHull ℝ _ ⟨3, by ext c; fin_cases c <;> simp [mxJ, mxU]⟩
    · simp at hi
    · exact subset_convexHull ℝ _ ⟨0, by ext c; fin_cases c <;> simp [mxJ, mxU] <;> ring⟩
    · exact subset_convexHull ℝ _ ⟨1, by ext c; fin_cases c <;> simp [mxJ, mxU] <;> ring⟩
    · simp at hi
    · exact subset_convexHull ℝ _ ⟨4, by ext c; fin_cases c <;> simp [mxJ, mxU] <;> ring⟩
    · exact subset_convexHull ℝ _ ⟨8, by ext c; fin_cases c <;> simp [mxJ, mxU] <;> ring⟩
    · exact subset_convexHull ℝ _ ⟨5, by ext c; fin_cases c <;> simp [mxJ, mxU] <;> ring⟩
    · simp at hi
    · exact subset_convexHull ℝ _ ⟨6, by ext c; fin_cases c <;> simp [mxJ, mxU] <;> ring⟩
    · exact subset_convexHull ℝ _ ⟨7, by ext c; fin_cases c <;> simp [mxJ, mxU] <;> ring⟩
    · simp at hi
  · intro i hi; fin_cases i
    · exact mem_hull_two (mxU f g) 1 4 (1 / 2) (by norm_num) (by norm_num)
        (by ext c; fin_cases c <;> simp [mxJ, mxU, mxN2] <;> ring)
    · exact subset_convexHull ℝ _ ⟨3, by ext c; fin_cases c <;> simp [mxJ, mxU, mxN2]⟩
    · simp at hi
    · exact mem_hull_three (mxU f g) 1 3 5 (f / (2 * (1 - f))) ((1 - f / (2 * (1 - f))) * g / (1 + g))
        ((1 - f / (2 * (1 - f))) / (1 + g)) (div_nonneg hf0.le (by linarith))
        (div_nonneg (mul_nonneg hal hg) h1g.le) (div_nonneg hal h1g.le) (by field_simp; ring)
        (by ext c; fin_cases c <;> simp [mxJ, mxU, mxN2] <;> field_simp <;> ring)
    · exact subset_convexHull ℝ _ ⟨1, by ext c; fin_cases c <;> simp [mxJ, mxU, mxN2] <;> ring⟩
    · simp at hi
    · exact subset_convexHull ℝ _ ⟨4, by ext c; fin_cases c <;> simp [mxJ, mxU, mxN2] <;> ring⟩
    · exact mem_hull_two (mxU f g) 7 5 ((1 / 2 - f) / (1 - f)) (div_nonneg (by linarith) h1f.le)
        ((div_le_one h1f).2 (by linarith)) (by ext c; fin_cases c <;> simp [mxJ, mxU, mxN2] <;> field_simp <;> ring)
    · exact subset_convexHull ℝ _ ⟨5, by ext c; fin_cases c <;> simp [mxJ, mxU, mxN2] <;> ring⟩
    · simp at hi
    · exact mem_hull_two (mxU f g) 7 5 ((1 - 3 * f / 2) / (1 - f)) (div_nonneg (by linarith) h1f.le)
        ((div_le_one h1f).2 (by linarith)) (by ext c; fin_cases c <;> simp [mxJ, mxU, mxN2] <;> field_simp <;> ring)
    · exact subset_convexHull ℝ _ ⟨7, by ext c; fin_cases c <;> simp [mxJ, mxU, mxN2] <;> ring⟩
    · simp at hi
  · intro j hj; fin_cases j
    · simp at hj
    · simp at hj
    · exact ⟨0, rfl, by ext c; fin_cases c <;> simp [mxJ, mxN2] <;> ring⟩
    · simp at hj
    · simp at hj
    · exact ⟨3, rfl, by ext c; fin_cases c <;> simp [mxJ, mxN2] <;> ring⟩
    · simp at hj
    · simp at hj
    · simp at hj
    · exact ⟨7, rfl, by ext c; fin_cases c <;> simp [mxJ, mxN2] <;> ring⟩
    · simp at hj
    · simp at hj
    · exact ⟨10, rfl, by ext c; fin_cases c <;> simp [mxJ, mxN2] <;> ring⟩

/-- **the quadrant of the union is the piece** -/
theorem mx_quadrant (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) :
    mxK f g ∩ {z | lin3 mxN1 z ≤ 1 + g} ∩ {z | lin3 mxN2 z ≤ 1} = pin3 f g := by
  rw [mxK, mx_cut1 hf0.le hf1 hg, mx_cut2 hf0 hf1 hg, mxU_hull]

set_option maxHeartbeats 4000000 in
theorem mx_perm1 : ∀ i, ∃ j, mxS1 g (mxV f g i) = mxV f g j := by
  intro i; fin_cases i
  · exact ⟨7, by rw [mxS1_apply]; ext c; fin_cases c <;> simp [mxV] <;> ring⟩
  · exact ⟨8, by rw [mxS1_apply]; ext c; fin_cases c <;> simp [mxV] <;> ring⟩
  · exact ⟨9, by rw [mxS1_apply]; ext c; fin_cases c <;> simp [mxV] <;> ring⟩
  · exact ⟨10, by rw [mxS1_apply]; ext c; fin_cases c <;> simp [mxV] <;> ring⟩
  · exact ⟨11, by rw [mxS1_apply]; ext c; fin_cases c <;> simp [mxV] <;> ring⟩
  · exact ⟨12, by rw [mxS1_apply]; ext c; fin_cases c <;> simp [mxV] <;> ring⟩
  · exact ⟨13, by rw [mxS1_apply]; ext c; fin_cases c <;> simp [mxV] <;> ring⟩
  · exact ⟨0, by rw [mxS1_apply]; ext c; fin_cases c <;> simp [mxV] <;> ring⟩
  · exact ⟨1, by rw [mxS1_apply]; ext c; fin_cases c <;> simp [mxV] <;> ring⟩
  · exact ⟨2, by rw [mxS1_apply]; ext c; fin_cases c <;> simp [mxV] <;> ring⟩
  · exact ⟨3, by rw [mxS1_apply]; ext c; fin_cases c <;> simp [mxV] <;> ring⟩
  · exact ⟨4, by rw [mxS1_apply]; ext c; fin_cases c <;> simp [mxV] <;> ring⟩
  · exact ⟨5, by rw [mxS1_apply]; ext c; fin_cases c <;> simp [mxV] <;> ring⟩
  · exact ⟨6, by rw [mxS1_apply]; ext c; fin_cases c <;> simp [mxV] <;> ring⟩

set_option maxHeartbeats 4000000 in
theorem mx_perm2 : ∀ i, ∃ j, mxS2 (mxV f g i) = mxV f g j := by
  intro i; fin_cases i
  · exact ⟨2, by rw [mxS2_apply]; ext c; fin_cases c <;> simp [mxV] <;> mxr⟩
  · exact ⟨1, by rw [mxS2_apply]; ext c; fin_cases c <;> simp [mxV] <;> mxr⟩
  · exact ⟨0, by rw [mxS2_apply]; ext c; fin_cases c <;> simp [mxV] <;> mxr⟩
  · exact ⟨5, by rw [mxS2_apply]; ext c; fin_cases c <;> simp [mxV] <;> mxr⟩
  · exact ⟨4, by rw [mxS2_apply]; ext c; fin_cases c <;> simp [mxV] <;> mxr⟩
  · exact ⟨3, by rw [mxS2_apply]; ext c; fin_cases c <;> simp [mxV] <;> mxr⟩
  · exact ⟨6, by rw [mxS2_apply]; ext c; fin_cases c <;> simp [mxV] <;> mxr⟩
  · exact ⟨9, by rw [mxS2_apply]; ext c; fin_cases c <;> simp [mxV] <;> mxr⟩
  · exact ⟨8, by rw [mxS2_apply]; ext c; fin_cases c <;> simp [mxV] <;> mxr⟩
  · exact ⟨7, by rw [mxS2_apply]; ext c; fin_cases c <;> simp [mxV] <;> mxr⟩
  · exact ⟨12, by rw [mxS2_apply]; ext c; fin_cases c <;> simp [mxV] <;> mxr⟩
  · exact ⟨11, by rw [mxS2_apply]; ext c; fin_cases c <;> simp [mxV] <;> mxr⟩
  · exact ⟨10, by rw [mxS2_apply]; ext c; fin_cases c <;> simp [mxV] <;> mxr⟩
  · exact ⟨13, by rw [mxS2_apply]; ext c; fin_cases c <;> simp [mxV] <;> mxr⟩

theorem mx_h1 (z : Space) : lin3 mxN1 (mxS1 g z) = 2 * (1 + g) - lin3 mxN1 z := by
  simp [mxS1_apply, mxN1, lin3_apply]; ring
theorem mx_h2 (z : Space) : lin3 mxN2 (mxS2 z) = 2 * 1 - lin3 mxN2 z := by
  simp [mxS2_apply, mxN2, lin3_apply]; mxr
theorem mx_h21 (z : Space) : lin3 mxN1 (mxS2 z) = lin3 mxN1 z := by
  simp [mxS2_apply, mxN1, lin3_apply]
theorem mx_h12 (z : Space) : lin3 mxN2 (mxS1 g z) = lin3 mxN2 z := by
  simp [mxS1_apply, mxN2, lin3_apply]
theorem mx_i1 (z : Space) : mxS1 g (mxS1 g z) = z := by
  rw [mxS1_apply, mxS1_apply]; ext c; fin_cases c <;> simp <;> ring
theorem mx_i2 (z : Space) : mxS2 (mxS2 z) = z := by
  rw [mxS2_apply, mxS2_apply]; ext c; fin_cases c <;> simp <;> mxr

theorem mxN1_ne : mxN1 ≠ 0 := ne_zero_of_coord 2 (by simp [mxN1])
theorem mxN2_ne : mxN2 ≠ 0 := ne_zero_of_coord 0 (by simp [mxN2])

/-- **the union of four pieces** (height-1 frame): the hull of the fourteen corners is the union of the piece, its mirror
images in the base plane and in the side plane, and their half-turn image, with pairwise disjoint interiors -/
theorem mx_union (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) :
    mxK f g = ⋃ i, quadMots (mxS1 g) mxS2 i '' pin3 f g ∧
      Pairwise fun i j => Disjoint (interior (quadMots (mxS1 g) mxS2 i '' pin3 f g))
        (interior (quadMots (mxS1 g) mxS2 j '' pin3 f g)) := by
  rw [← mx_quadrant hf0 hf1 hg]
  exact ⟨quad_union (mxS1 g) mxS2 mxN1 mxN2 (1 + g) 1 (maps_hull _ _ mx_perm1) (maps_hull _ _ mx_perm2) mx_h1 mx_h2
      mx_h21 mx_h12 mx_i1 mx_i2,
    quad_disjoint (mxS1 g) mxS2 mxN1 mxN2 mxN1_ne mxN2_ne (1 + g) 1 (fun z hz => hz.1.2) (fun z hz => hz.2) mx_h1 mx_h2
      mx_h21 mx_h12⟩

end P7XMedCut

end GoldbergRevisited
