module

public import GoldbergRevisited.P4CutCert
public import GoldbergRevisited.Hepta7XXIX
public import GoldbergRevisited.HexaLattice
public import GoldbergRevisited.Transfer

@[expose] public section

/-!
# The quadrant of a body kept by two perpendicular mirrors (from Part VII's `P7Type3.lean`)

Vendored for Part V from the Part VII entry (goldberg-revisited-part7-lean, branch `v2-twelve-x`, commit 459fe6e, module
`P7Type3.lean`; DICTO with Claude Code): the declarations that the median modules `P7XMed*.lean` use, word for word; the others
of that module (`pinTri_eq_pin3H`, `faceData_dod`, `union_transfer`, `conj_of_lin`, `quad_conj`) are not carried.

* `quad_union`, `quad_disjoint`: a convex body `K` kept by two commuting mirrors `s₁, s₂` in perpendicular planes is the union
  of the four images of its quadrant `Q = K ∩ {l₁ ≤ d₁} ∩ {l₂ ≤ d₂}`, with pairwise disjoint interiors (each two are separated by
  one of the planes).
* `maps_hull`, `lin_image_hull`: motions and linear maps on hulls of finitely many corners.
-/

namespace GoldbergRevisited

open Set MeasureTheory

section P7Quad

theorem sq3_sq : sq3 ^ 2 = 3 := by rw [sq]; exact sq3_mul

/-- two sets on the two sides of a plane have disjoint interiors -/
theorem disj_sides {X Y : Set Space} (n : Space) (hn : n ≠ 0) (d : ℝ) (hX : ∀ z ∈ X, lin3 n z ≤ d)
    (hY : ∀ z ∈ Y, d ≤ lin3 n z) : Disjoint (interior X) (interior Y) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
  apply interior_eq_empty_of_null
  refine null_of_sides hn (c := d) (fun z hz => ?_) (fun z hz => ?_)
  · have := hX z hz; rw [lin3_apply] at this; rw [inner3]; exact this
  · have := hY z hz; rw [lin3_apply] at this; rw [inner3]; exact this

/-- the four motions of the quadrant: the identity, `s₁`, `s₂`, `s₁ ∘ s₂` -/
noncomputable def quadMots (s1 s2 : Space ≃ᵃⁱ[ℝ] Space) : Fin 4 → Space ≃ᵃⁱ[ℝ] Space :=
  ![AffineIsometryEquiv.refl ℝ Space, s1, s2, s2.trans s1]

/-- **a body kept by two commuting mirrors in perpendicular planes is the union of the four images of its quadrant** -/
theorem quad_union {K : Set Space} (s1 s2 : Space ≃ᵃⁱ[ℝ] Space) (n1 n2 : Space) (d1 d2 : ℝ)
    (hK1 : ∀ z ∈ K, s1 z ∈ K) (hK2 : ∀ z ∈ K, s2 z ∈ K)
    (h1 : ∀ z, lin3 n1 (s1 z) = 2 * d1 - lin3 n1 z) (h2 : ∀ z, lin3 n2 (s2 z) = 2 * d2 - lin3 n2 z)
    (h21 : ∀ z, lin3 n1 (s2 z) = lin3 n1 z) (h12 : ∀ z, lin3 n2 (s1 z) = lin3 n2 z)
    (i1 : ∀ z, s1 (s1 z) = z) (i2 : ∀ z, s2 (s2 z) = z) :
    K = ⋃ i, quadMots s1 s2 i '' (K ∩ {z | lin3 n1 z ≤ d1} ∩ {z | lin3 n2 z ≤ d2}) := by
  ext x
  simp only [mem_iUnion, mem_image, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro hx
    by_cases a : lin3 n1 x ≤ d1 <;> by_cases b : lin3 n2 x ≤ d2
    · exact ⟨0, x, ⟨⟨hx, a⟩, b⟩, rfl⟩
    · refine ⟨2, s2 x, ⟨⟨hK2 x hx, by rw [h21]; exact a⟩, by rw [h2]; linarith⟩, i2 x⟩
    · refine ⟨1, s1 x, ⟨⟨hK1 x hx, by rw [h1]; linarith⟩, by rw [h12]; exact b⟩, i1 x⟩
    · refine ⟨3, s2 (s1 x), ⟨⟨hK2 _ (hK1 x hx), by rw [h21, h1]; linarith⟩, by rw [h2, h12]; linarith⟩, ?_⟩
      simp [quadMots, i2, i1]
  · rintro ⟨i, y, ⟨⟨hy, -⟩, -⟩, rfl⟩
    fin_cases i
    · exact hy
    · exact hK1 y hy
    · exact hK2 y hy
    · exact hK1 _ (hK2 y hy)

/-- **the four images of the quadrant have pairwise disjoint interiors** -/
theorem quad_disjoint {Q : Set Space} (s1 s2 : Space ≃ᵃⁱ[ℝ] Space) (n1 n2 : Space) (hn1 : n1 ≠ 0) (hn2 : n2 ≠ 0)
    (d1 d2 : ℝ) (hQ1 : ∀ z ∈ Q, lin3 n1 z ≤ d1) (hQ2 : ∀ z ∈ Q, lin3 n2 z ≤ d2)
    (h1 : ∀ z, lin3 n1 (s1 z) = 2 * d1 - lin3 n1 z) (h2 : ∀ z, lin3 n2 (s2 z) = 2 * d2 - lin3 n2 z)
    (h21 : ∀ z, lin3 n1 (s2 z) = lin3 n1 z) (h12 : ∀ z, lin3 n2 (s1 z) = lin3 n2 z) :
    Pairwise fun i j => Disjoint (interior (quadMots s1 s2 i '' Q)) (interior (quadMots s1 s2 j '' Q)) := by
  have A0 : ∀ z ∈ quadMots s1 s2 0 '' Q, lin3 n1 z ≤ d1 ∧ lin3 n2 z ≤ d2 := by
    rintro _ ⟨y, hy, rfl⟩; exact ⟨hQ1 y hy, hQ2 y hy⟩
  have A1 : ∀ z ∈ quadMots s1 s2 1 '' Q, d1 ≤ lin3 n1 z ∧ lin3 n2 z ≤ d2 := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [quadMots, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h1, h12]; exact ⟨by linarith [hQ1 y hy], hQ2 y hy⟩
  have A2 : ∀ z ∈ quadMots s1 s2 2 '' Q, lin3 n1 z ≤ d1 ∧ d2 ≤ lin3 n2 z := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [quadMots, Matrix.cons_val]
    rw [h21, h2]; exact ⟨hQ1 y hy, by linarith [hQ2 y hy]⟩
  have A3 : ∀ z ∈ quadMots s1 s2 3 '' Q, d1 ≤ lin3 n1 z ∧ d2 ≤ lin3 n2 z := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [quadMots, Matrix.cons_val, AffineIsometryEquiv.coe_trans, Function.comp_apply]
    rw [h1, h21, h12, h2]; exact ⟨by linarith [hQ1 y hy], by linarith [hQ2 y hy]⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact disj_sides n1 hn1 d1 (fun z hz => (A0 z hz).1) (fun z hz => (A1 z hz).1)
    | exact (disj_sides n1 hn1 d1 (fun z hz => (A0 z hz).1) (fun z hz => (A1 z hz).1)).symm
    | exact disj_sides n2 hn2 d2 (fun z hz => (A0 z hz).2) (fun z hz => (A2 z hz).2)
    | exact (disj_sides n2 hn2 d2 (fun z hz => (A0 z hz).2) (fun z hz => (A2 z hz).2)).symm
    | exact disj_sides n1 hn1 d1 (fun z hz => (A0 z hz).1) (fun z hz => (A3 z hz).1)
    | exact (disj_sides n1 hn1 d1 (fun z hz => (A0 z hz).1) (fun z hz => (A3 z hz).1)).symm
    | exact disj_sides n1 hn1 d1 (fun z hz => (A2 z hz).1) (fun z hz => (A1 z hz).1)
    | exact (disj_sides n1 hn1 d1 (fun z hz => (A2 z hz).1) (fun z hz => (A1 z hz).1)).symm
    | exact disj_sides n2 hn2 d2 (fun z hz => (A1 z hz).2) (fun z hz => (A3 z hz).2)
    | exact (disj_sides n2 hn2 d2 (fun z hz => (A1 z hz).2) (fun z hz => (A3 z hz).2)).symm
    | exact disj_sides n1 hn1 d1 (fun z hz => (A2 z hz).1) (fun z hz => (A3 z hz).1)
    | exact (disj_sides n1 hn1 d1 (fun z hz => (A2 z hz).1) (fun z hz => (A3 z hz).1)).symm

/-- a motion permuting the corners keeps their hull -/
theorem maps_hull {n : ℕ} (g : Space ≃ᵃⁱ[ℝ] Space) (V : Fin n → Space) (h : ∀ i, ∃ j, g (V i) = V j) :
    ∀ z ∈ convexHull ℝ (range V), g z ∈ convexHull ℝ (range V) := by
  intro z hz
  have : g '' convexHull ℝ (range V) ⊆ convexHull ℝ (range V) := by
    rw [image_hull]
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := h i
    rw [hj]; exact subset_convexHull ℝ _ ⟨j, rfl⟩
  exact this ⟨z, hz, rfl⟩

/-- a linear equivalence carries the hull of finitely many corners to the hull of their images -/
theorem lin_image_hull {n : ℕ} (T : Space ≃L[ℝ] Space) (V : Fin n → Space) :
    T '' convexHull ℝ (range V) = convexHull ℝ (range fun i => T (V i)) := by
  rw [show (⇑T : Space → Space) = ⇑(T.toLinearEquiv.toLinearMap) from rfl, LinearMap.image_convexHull, ← Set.range_comp]
  rfl

/-- the translation by `v`, applied -/
theorem constVAdd_apply' (v z : Space) : AffineIsometryEquiv.constVAdd ℝ Space v z = v + z := rfl

end P7Quad

end GoldbergRevisited
