module

public import GoldbergRevisited.P7XMedGen

@[expose] public section

/-!
# 12-X and 12-X-0 on the median (Part VII): the pinwheel tiling of 7-XXIX with mirrored layers

Vendored for Part V from the Part VII entry (goldberg-revisited-part7-lean, branch `v2-twelve-x`, commit 459fe6e; DICTO with Claude
Code): declarations and proofs unchanged, only the import lines adapted to this repository.

Part IV's triangular pinwheel piece `pin3 f g` (`Hepta7XXIX.lean`, height normalised to 1, `0 ≤ f ≤ 1/2`, `g ≥ 0`) lies in
the triangular prism `Δ × [-1 - g, 1 + g]` (`InTri`), and its six images under the turns about the axis and the half-turns
about the horizontal axes through the centre (`hex6`, Part IV's `tr0 … tr5`) fill that prism. Here the neighbouring prisms
are filled by **mirror images**: `mxS1 g` is the mirror in the base plane `z = -1 - g` of the piece, `mxS2` the mirror in the
vertical plane `x - √3 y = 1` of a side of the triangle (the plane of the piece's five-cornered face), and the four motions
`quadMots (mxS1 g) mxS2` (identity, `mxS1`, `mxS2`, their product) carry the prism to the four prisms of the rhombic box
`InRh2` (the triangle and its mirror image, the layer and the one below). The 24 pieces `mxG g (j, k)` (`k`-th hexad motion,
then the `j`-th mirror motion) and their translates by the lattice `mxB g` (rhombic cell, height `4 + 4 g`) tile space
(`mx_isTiling`): translates of the box are separated by its slabs (`mx_far`), pieces in different prisms by the base plane
or the side plane (`mx_cells_null`), pieces in the same prism by Part IV's planes (`pin3_int_…`, moved by the mirror motion),
and the volume of the 24 pieces is the covolume (Part IV's `pin3_volume`).
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

section P7XMedTile

variable {f g : ℝ}

/-- the linear part of the mirror in the base plane -/
noncomputable def mxM1 : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]]
theorem mxM1_ortho : OrthoR mxM1 := by
  unfold OrthoR; simp [mxM1]
/-- **the mirror in the base plane** `z = -1 - g` of the piece -/
noncomputable def mxS1 (g : ℝ) : Space ≃ᵃⁱ[ℝ] Space := isoR mxM1 mxM1_ortho !₂[0, 0, -2 - 2 * g]
theorem mxS1_apply (g : ℝ) (z : Space) : mxS1 g z = !₂[z 0, z 1, -2 - 2 * g - z 2] := by
  ext i; fin_cases i <;> simp [mxS1, isoR_coord, mxM1] <;> ring

/-- the linear part of the mirror in the side plane -/
noncomputable def mxM2 : Fin 3 → Fin 3 → ℝ := ![![1/2, sq3/2, 0], ![sq3/2, -1/2, 0], ![0, 0, 1]]
theorem mxM2_ortho : OrthoR mxM2 := by
  unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [mxM2] <;> ring_nf <;> nlinarith [sq3_mul]
/-- **the mirror in the side plane** `x - √3 y = 1` (through the corner `(1, 0)` and the corner `(-1/2, -√3/2)` of the triangle) -/
noncomputable def mxS2 : Space ≃ᵃⁱ[ℝ] Space := isoR mxM2 mxM2_ortho !₂[1/2, -sq3/2, 0]
theorem mxS2_apply (z : Space) :
    mxS2 z = !₂[1/2 + z 0/2 + sq3 * z 1/2, -sq3/2 + sq3 * z 0/2 - z 1/2, z 2] := by
  ext i; fin_cases i <;> simp [mxS2, isoR_coord, mxM2] <;> ring

/-- the six motions of the piece in its prism (Part IV's `tr0 … tr5`) -/
noncomputable def hex6 : Fin 6 → Space ≃ᵃⁱ[ℝ] Space := ![tr0, tr1, tr2, tr3, tr4, tr5]

/-- **the 24 pieces of the rhombic box**: the `k`-th hexad motion, then the `j`-th mirror motion -/
noncomputable def mxG (g : ℝ) (p : Fin 4 × Fin 6) : Space ≃ᵃⁱ[ℝ] Space := (hex6 p.2).trans (quadMots (mxS1 g) mxS2 p.1)

theorem mxG_image (p : Fin 4 × Fin 6) (S : Set Space) :
    mxG g p '' S = quadMots (mxS1 g) mxS2 p.1 '' (hex6 p.2 '' S) := by
  rw [mxG, AffineIsometryEquiv.coe_trans, image_comp]

/-- the lattice: the rhombic cell and the double layer -/
noncomputable def mxB (g : ℝ) : Fin 3 → Space := ![!₂[3 / 2, -sq3 / 2, 0], !₂[0, sq3, 0], !₂[0, 0, 4 + 4 * g]]

theorem latR_mxB (x : Fin 3 → ℤ) :
    latR (mxB g) x = !₂[3 / 2 * (x 0 : ℝ), -sq3 / 2 * (x 0 : ℝ) + sq3 * (x 1 : ℝ), (4 + 4 * g) * (x 2 : ℝ)] := by
  ext i; fin_cases i <;> simp [latR, mxB, Fin.sum_univ_three] <;> ring

/-- the rhombic box: the triangle, its mirror image in the side plane, the layer and the one below -/
def InRh2 (g : ℝ) (z : Space) : Prop :=
  -(1 / 2) ≤ z 0 ∧ z 0 ≤ 1 ∧ -2 * sq3 ≤ 3 * z 1 + sq3 * z 0 ∧ 3 * z 1 + sq3 * z 0 ≤ sq3 ∧ -3 - 3 * g ≤ z 2 ∧ z 2 ≤ 1 + g

set_option maxHeartbeats 2000000 in
/-- **lattice translates of the rhombic box are separated by its slabs** -/
theorem mx_far (hg : 0 ≤ g) {A B : Set Space} (hA : ∀ z ∈ A, InRh2 g z) (hB : ∀ z ∈ B, InRh2 g z)
    {x : Fin 3 → ℤ} (hx : x ≠ 0) : volume (A ∩ (latR (mxB g) x +ᵥ B)) = 0 := by
  have hc : (0 : ℝ) ≤ 4 + 4 * g := by linarith
  have hs := sq3_pos
  have hx' : ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := fun ⟨a, b, c⟩ => hx (funext fun r => by fin_cases r <;> simp [a, b, c])
  rcases (by omega : 1 ≤ x 2 ∨ x 2 ≤ -1 ∨ 1 ≤ x 0 ∨ x 0 ≤ -1 ∨ 1 ≤ x 1 ∨ x 1 ≤ -1) with h | h | h | h | h | h
  · have hr : (1 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast h
    refine null_of_sides (N := !₂[0, 0, 1]) (c := 1 + g) (ne_zero_of_coord 2 (by simp)) ?_ ?_
    · intro z hz; obtain ⟨_, _, _, _, _, h6⟩ := hA z hz; simp [inner3]; linarith
    · rintro _ ⟨w, hw, rfl⟩; obtain ⟨_, _, _, _, h5, _⟩ := hB w hw
      simp [inner3, latR_mxB, vadd_eq_add]; nlinarith [mul_le_mul_of_nonneg_left hr hc]
  · have hr : (x 2 : ℝ) ≤ -1 := by exact_mod_cast h
    refine null_of_sides (N := !₂[0, 0, -1]) (c := 3 + 3 * g) (ne_zero_of_coord 2 (by simp)) ?_ ?_
    · intro z hz; obtain ⟨_, _, _, _, h5, _⟩ := hA z hz; simp [inner3]; linarith
    · rintro _ ⟨w, hw, rfl⟩; obtain ⟨_, _, _, _, _, h6⟩ := hB w hw
      simp [inner3, latR_mxB, vadd_eq_add]; nlinarith [mul_le_mul_of_nonneg_left hr hc]
  · have hr : (1 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast h
    refine null_of_sides (N := !₂[1, 0, 0]) (c := 1) (ne_zero_of_coord 0 (by simp)) ?_ ?_
    · intro z hz; obtain ⟨_, h2, _, _, _, _⟩ := hA z hz; simp [inner3]; linarith
    · rintro _ ⟨w, hw, rfl⟩; obtain ⟨h1, _, _, _, _, _⟩ := hB w hw
      simp [inner3, latR_mxB, vadd_eq_add]; linarith
  · have hr : (x 0 : ℝ) ≤ -1 := by exact_mod_cast h
    refine null_of_sides (N := !₂[-1, 0, 0]) (c := 1 / 2) (ne_zero_of_coord 0 (by simp)) ?_ ?_
    · intro z hz; obtain ⟨h1, _, _, _, _, _⟩ := hA z hz; simp [inner3]; linarith
    · rintro _ ⟨w, hw, rfl⟩; obtain ⟨_, h2, _, _, _, _⟩ := hB w hw
      simp [inner3, latR_mxB, vadd_eq_add]; linarith
  · have hr : (1 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast h
    refine null_of_sides (N := !₂[sq3, 3, 0]) (c := sq3) (ne_zero_of_coord 1 (by simp)) ?_ ?_
    · intro z hz; obtain ⟨_, _, _, h4, _, _⟩ := hA z hz; simp [inner3]; linarith
    · rintro _ ⟨w, hw, rfl⟩; obtain ⟨_, _, h3, _, _, _⟩ := hB w hw
      simp [inner3, latR_mxB, vadd_eq_add]; nlinarith [mul_le_mul_of_nonneg_left hr hs.le, sq3_mul]
  · have hr : (x 1 : ℝ) ≤ -1 := by exact_mod_cast h
    refine null_of_sides (N := !₂[-sq3, -3, 0]) (c := 2 * sq3) (ne_zero_of_coord 1 (by simp)) ?_ ?_
    · intro z hz; obtain ⟨_, _, h3, _, _, _⟩ := hA z hz; simp [inner3]; linarith
    · rintro _ ⟨w, hw, rfl⟩; obtain ⟨_, _, _, h4, _, _⟩ := hB w hw
      simp [inner3, latR_mxB, vadd_eq_add]; nlinarith [mul_le_mul_of_nonneg_left hr hs.le, sq3_mul]

set_option maxHeartbeats 2000000 in
/-- the six hexad images of the piece lie in the triangular prism -/
theorem hex6_in (hf0 : 0 ≤ f) (hf1 : 0 ≤ 1 - 2 * f) (hg : 0 ≤ g) (k : Fin 6) :
    ∀ z ∈ hex6 k '' pin3 f g, InTri g z := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := pin3_box hf0 hf1 hg w hw
  fin_cases k <;>
  simp only [hex6, InTri, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, tr0_apply, tr1_apply, tr2_apply, tr3_apply, tr4_apply, tr5_apply] <;>
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try simp) <;>
    nlinarith [sq3_mul, sq3_pos, congrArg (· * w 0) sq3_mul, congrArg (· * w 1) sq3_mul,
      mul_le_mul_of_nonneg_left b1 sq3_pos.le, mul_le_mul_of_nonneg_left b2 sq3_pos.le,
      mul_le_mul_of_nonneg_left b3 sq3_pos.le]

/-- the triangle -/
def MxTriA (z : Space) : Prop := -(1 / 2) ≤ z 0 ∧ z 0 + sq3 * z 1 ≤ 1 ∧ z 0 - sq3 * z 1 ≤ 1
/-- its mirror image in the side plane -/
def MxTriB (z : Space) : Prop := z 0 ≤ 1 ∧ 1 ≤ z 0 - sq3 * z 1 ∧ -2 ≤ z 0 + sq3 * z 1
/-- the layer -/
def MxUp (g : ℝ) (z : Space) : Prop := -1 - g ≤ z 2 ∧ z 2 ≤ 1 + g
/-- the layer below -/
def MxLo (g : ℝ) (z : Space) : Prop := -3 - 3 * g ≤ z 2 ∧ z 2 ≤ -1 - g

/-- the prism of the `j`-th mirror motion: the triangle (`j = 0, 1`) or its mirror image (`j = 2, 3`), the layer (`j = 0, 2`)
or the one below (`j = 1, 3`) -/
def MxCell (g : ℝ) (j : Fin 4) (z : Space) : Prop :=
  ![MxTriA z ∧ MxUp g z, MxTriA z ∧ MxLo g z, MxTriB z ∧ MxUp g z, MxTriB z ∧ MxLo g z] j

set_option maxHeartbeats 2000000 in
/-- the `j`-th mirror motion carries the triangular prism to the `j`-th prism -/
theorem mx_cell (j : Fin 4) (z : Space) (hz : InTri g z) : MxCell g j (quadMots (mxS1 g) mxS2 j z) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := hz
  fin_cases j <;>
  simp only [MxCell, MxTriA, MxTriB, MxUp, MxLo, quadMots, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_refl, id_eq, mxS1_apply, mxS2_apply, PiLp.toLp_apply] <;>
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [sq3_mul, sq3_pos, congrArg (· * z 0) sq3_mul, congrArg (· * z 1) sq3_mul,
      mul_le_mul_of_nonneg_left b1 sq3_pos.le, mul_le_mul_of_nonneg_left b2 sq3_pos.le,
      mul_le_mul_of_nonneg_left b3 sq3_pos.le]

set_option maxHeartbeats 2000000 in
/-- every prism lies in the rhombic box -/
theorem mx_cell_box (hg : 0 ≤ g) (j : Fin 4) (z : Space) (hz : MxCell g j z) : InRh2 g z := by
  fin_cases j <;> simp only [MxCell, MxTriA, MxTriB, MxUp, MxLo, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz <;>
  obtain ⟨⟨b1, b2, b3⟩, b4, b5⟩ := hz <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith [sq3_mul, sq3_pos, mul_le_mul_of_nonneg_left b1 sq3_pos.le, mul_le_mul_of_nonneg_left b2 sq3_pos.le,
      mul_le_mul_of_nonneg_left b3 sq3_pos.le]

set_option maxHeartbeats 4000000 in
/-- **pieces in different prisms meet in a null set** (the base plane or the side plane) -/
theorem mx_cells_null {A B : Set Space} {j j' : Fin 4} (hj : j ≠ j') (hA : ∀ z ∈ A, MxCell g j z)
    (hB : ∀ z ∈ B, MxCell g j' z) : volume (A ∩ B) = 0 := by
  have side : ∀ {X Y : Set Space}, (∀ z ∈ X, z 0 - sq3 * z 1 ≤ 1) → (∀ z ∈ Y, 1 ≤ z 0 - sq3 * z 1) →
      volume (X ∩ Y) = 0 := fun hX hY =>
    null_of_sides (N := !₂[1, -sq3, 0]) (c := 1) (ne_zero_of_coord 0 (by simp))
      (fun z hz => by have := hX z hz; simp [inner3]; linarith) (fun z hz => by have := hY z hz; simp [inner3]; linarith)
  have base : ∀ {X Y : Set Space}, (∀ z ∈ X, -1 - g ≤ z 2) → (∀ z ∈ Y, z 2 ≤ -1 - g) → volume (X ∩ Y) = 0 :=
    fun hX hY =>
    null_of_sides (N := !₂[0, 0, -1]) (c := 1 + g) (ne_zero_of_coord 2 (by simp))
      (fun z hz => by have := hX z hz; simp [inner3]; linarith) (fun z hz => by have := hY z hz; simp [inner3]; linarith)
  fin_cases j <;> fin_cases j' <;> simp only [MxCell, MxTriA, MxTriB, MxUp, MxLo, Fin.zero_eta, Fin.isValue, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA hB
  all_goals first
    | exact absurd rfl hj
    | exact base (fun z hz => (hA z hz).2.1) (fun z hz => (hB z hz).2.2)
    | (rw [inter_comm]; exact base (fun z hz => (hB z hz).2.1) (fun z hz => (hA z hz).2.2))
    | exact side (fun z hz => (hA z hz).1.2.2) (fun z hz => (hB z hz).1.2.1)
    | (rw [inter_comm]; exact side (fun z hz => (hB z hz).1.2.2) (fun z hz => (hA z hz).1.2.1))

/-- pieces of the same prism: Part IV's fifteen pairs -/
theorem hex6_int (hf0 : 0 ≤ f) (hf1 : 0 ≤ 1 - 2 * f) (hg : 0 ≤ g) {k k' : Fin 6} (hkk : k ≠ k') :
    volume (hex6 k '' pin3 f g ∩ hex6 k' '' pin3 f g) = 0 := by
  fin_cases k <;> fin_cases k' <;> simp only [hex6, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hkk ⊢
  · exact absurd rfl hkk
  · exact pin3_int_0_1 hf0 hf1 hg
  · exact pin3_int_0_2 hf0 hf1 hg
  · exact pin3_int_0_3 hf0 hf1 hg
  · exact pin3_int_0_4 hf0 hf1 hg
  · exact pin3_int_0_5 hf0 hf1 hg
  · rw [inter_comm]; exact pin3_int_0_1 hf0 hf1 hg
  · exact absurd rfl hkk
  · exact pin3_int_1_2 hf0 hf1 hg
  · exact pin3_int_1_3 hf0 hf1 hg
  · exact pin3_int_1_4 hf0 hf1 hg
  · exact pin3_int_1_5 hf0 hf1 hg
  · rw [inter_comm]; exact pin3_int_0_2 hf0 hf1 hg
  · rw [inter_comm]; exact pin3_int_1_2 hf0 hf1 hg
  · exact absurd rfl hkk
  · exact pin3_int_2_3 hf0 hf1 hg
  · exact pin3_int_2_4 hf0 hf1 hg
  · exact pin3_int_2_5 hf0 hf1 hg
  · rw [inter_comm]; exact pin3_int_0_3 hf0 hf1 hg
  · rw [inter_comm]; exact pin3_int_1_3 hf0 hf1 hg
  · rw [inter_comm]; exact pin3_int_2_3 hf0 hf1 hg
  · exact absurd rfl hkk
  · exact pin3_int_3_4 hf0 hf1 hg
  · exact pin3_int_3_5 hf0 hf1 hg
  · rw [inter_comm]; exact pin3_int_0_4 hf0 hf1 hg
  · rw [inter_comm]; exact pin3_int_1_4 hf0 hf1 hg
  · rw [inter_comm]; exact pin3_int_2_4 hf0 hf1 hg
  · rw [inter_comm]; exact pin3_int_3_4 hf0 hf1 hg
  · exact absurd rfl hkk
  · exact pin3_int_4_5 hf0 hf1 hg
  · rw [inter_comm]; exact pin3_int_0_5 hf0 hf1 hg
  · rw [inter_comm]; exact pin3_int_1_5 hf0 hf1 hg
  · rw [inter_comm]; exact pin3_int_2_5 hf0 hf1 hg
  · rw [inter_comm]; exact pin3_int_3_5 hf0 hf1 hg
  · rw [inter_comm]; exact pin3_int_4_5 hf0 hf1 hg
  · exact absurd rfl hkk

theorem mxG_in (hf0 : 0 ≤ f) (hf1 : 0 ≤ 1 - 2 * f) (hg : 0 ≤ g) (p : Fin 4 × Fin 6) :
    ∀ z ∈ mxG g p '' pin3 f g, MxCell g p.1 z := by
  rw [mxG_image]
  rintro _ ⟨w, hw, rfl⟩
  exact mx_cell p.1 w (hex6_in hf0 hf1 hg p.2 w hw)

/-- **the pinwheel tiling of 7-XXIX with mirrored layers** (height 1) -/
theorem mx_isTiling (hf0 : 0 ≤ f) (hf1 : 0 ≤ 1 - 2 * f) (hg : 0 ≤ g) :
    IsTiling (pin3 f g) (fun p : (Fin 4 × Fin 6) × (Fin 3 → ℤ) =>
      (mxG g p.1).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR (mxB g) p.2))) := by
  have hdet : rdet (mxB g 0) (mxB g 1) (mxB g 2) = 24 * (sq3*g/4 + sq3/4) := by
    simp [mxB, rdet]; ring
  have hpos : 0 < 24 * (sq3*g/4 + sq3/4) := by nlinarith [sq3_pos]
  refine tiling_of_cells (b := mxB g) (by rw [hdet]; exact hpos.ne') (isCompact_pin3 f g) (convex_pin3 f g) (mxG g) ?_ ?_
  · intro p p' x hpx
    by_cases hx : x = 0
    · subst hx
      rw [latR_zero, zero_vadd]
      have hpp : p ≠ p' := fun h => hpx ⟨h, rfl⟩
      by_cases hj : p.1 = p'.1
      · have hk : p.2 ≠ p'.2 := fun h => hpp (Prod.ext hj h)
        rw [mxG_image, mxG_image, ← hj, ← image_inter (quadMots (mxS1 g) mxS2 p.1).injective,
          volume_isometry_image]
        exact hex6_int hf0 hf1 hg hk
      · exact mx_cells_null hj (mxG_in hf0 hf1 hg p) (mxG_in hf0 hf1 hg p')
    · exact mx_far hg (fun z hz => mx_cell_box hg _ z (mxG_in hf0 hf1 hg p z hz))
        (fun z hz => mx_cell_box hg _ z (mxG_in hf0 hf1 hg p' z hz)) hx
  · rw [hdet, abs_of_pos hpos]
    simp only [volume_isometry_image, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hv := pin3_volume hf0 hf1 hg
    rw [nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
    norm_num
    gcongr

end P7XMedTile

end GoldbergRevisited
