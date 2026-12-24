module

public import GoldbergRevisited.P5K24

@[expose] public section

/-!
# Goldberg's 9-XXIV (Koch 9/8-1), a Dirichlet region of the group I432, fills space (part 2)

Rows 6 to 11 of the separation check of `p5k24Cert` (module `P5K24`); the certificate checks, and the theorem.
-/

namespace GoldbergRevisited

open Set

section P5K24b


theorem p5k24Cert_row6 : p5k24Cert.sepRow ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k24Cert_row7 : p5k24Cert.sepRow ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k24Cert_row8 : p5k24Cert.sepRow ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k24Cert_row9 : p5k24Cert.sepRow ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k24Cert_row10 : p5k24Cert.sepRow ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k24Cert_row11 : p5k24Cert.sepRow ⟨11, by decide⟩ = true := by decide +kernel

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5k24Cert_check : p5k24Cert.check = true :=
  Cert.check_of_parts p5k24Cert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5k24Cert_reach0, p5k24Cert_reach1, p5k24Cert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 12 := hi
      interval_cases i
      exacts [p5k24Cert_row0, p5k24Cert_row1, p5k24Cert_row2, p5k24Cert_row3, p5k24Cert_row4, p5k24Cert_row5, p5k24Cert_row6, p5k24Cert_row7, p5k24Cert_row8, p5k24Cert_row9, p5k24Cert_row10, p5k24Cert_row11])

/-- **Goldberg's 9-XXIV (Koch 9/8-1)**: the Dirichlet region of the point `(1/12, 1/4, 5/12)` in its orbit under I432 (36-224, 15 edges) -/
def goldberg9XXIV : Set Space := convexHull ℝ {!₂[(-1/8), (1/4), (3/8)], !₂[0, 0, 0], !₂[0, 0, (1/2)], !₂[0, (1/2), (1/2)], !₂[(1/8), (1/4), (5/8)], !₂[(1/8), (3/8), (1/4)], !₂[(1/4), (1/8), (3/8)], !₂[(1/2), (1/2), (1/2)]}

theorem p5k24Cert_piece : p5k24Cert.piece = goldberg9XXIV := by
  rw [Cert.piece, hullL, goldberg9XXIV]
  congr 1
  simp only [p5k24Cert, p5k24Corners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **9-XXIV fills space** -/
theorem goldberg9XXIV_fillsSpace : FillsSpace goldberg9XXIV := p5k24Cert_piece ▸ Cert.fillsSpace p5k24Cert_check

/-- the half-turn about the 2-fold axis of the region -/
noncomputable def p5k24M : Fin 3 → Fin 3 → ℝ := ![![0, 0, (-1)], ![0, (-1), 0], ![(-1), 0, 0]]
theorem p5k24M_ortho : OrthoR p5k24M := by simp only [OrthoR, p5k24M]; norm_num
noncomputable def p5k24S : Space ≃ᵃⁱ[ℝ] Space := isoR p5k24M p5k24M_ortho !₂[(1/2), (1/2), (1/2)]
theorem p5k24S_apply (z : Space) : p5k24S z = !₂[(1/2) + ((-1) * z 2), (1/2) + ((-1) * z 1), (1/2) + ((-1) * z 0)] := by
  ext i; fin_cases i <;> simp [p5k24S, isoR_coord, p5k24M]
theorem p5k24S_invol (z : Space) : p5k24S (p5k24S z) = z := by
  rw [p5k24S_apply, p5k24S_apply]; ext i; fin_cases i <;> simp <;> ring

set_option maxHeartbeats 4000000 in
theorem p5k24S_sub : p5k24S '' goldberg9XXIV ⊆ goldberg9XXIV := by
  rw [goldberg9XXIV, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p5k24S_apply] <;> norm_num


/-- **Goldberg's 9-XXIX**: the half of 9-XXIV by the plane `2x + y + 2z = 5/4` through its 2-fold axis (10134-119, 18 edges) -/
def goldberg9XXIX : Set Space := goldberg9XXIV ∩ {z | inner ℝ (!₂[2, 1, 2] : Space) z ≤ (5/4)}

/-- **9-XXIX fills space**: the half-turn of the region exchanges the two halves -/
theorem goldberg9XXIX_fillsSpace : FillsSpace goldberg9XXIX :=
  fillsSpace_half goldberg9XXIV_fillsSpace (by rw [goldberg9XXIV]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (by rw [goldberg9XXIV]; exact convex_convexHull ℝ _) p5k24S
    (image_eq_of_invol p5k24S_invol p5k24S_sub) p5k24S_invol (ne_zero_of_coord 0 (by simp)) (5/4)
    (fun z => by rw [p5k24S_apply]; simp [inner3] <;> ring)

/-- **the further nine-faced space-filler 10053-119**: the half of 9-XXIV by the plane `x - y + z = 1/4` through its 2-fold axis (10053-119, 18 edges; not in Goldberg's table; it may occur in Koch's dissertation (1972), which we have not seen) -/
def ennea10053_119 : Set Space := goldberg9XXIV ∩ {z | inner ℝ (!₂[1, (-1), 1] : Space) z ≤ (1/4)}

/-- **the half 10053-119 fills space**: the half-turn of the region exchanges the two halves -/
theorem ennea10053_119_fillsSpace : FillsSpace ennea10053_119 :=
  fillsSpace_half goldberg9XXIV_fillsSpace (by rw [goldberg9XXIV]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (by rw [goldberg9XXIV]; exact convex_convexHull ℝ _) p5k24S
    (image_eq_of_invol p5k24S_invol p5k24S_sub) p5k24S_invol (ne_zero_of_coord 0 (by simp)) (1/4)
    (fun z => by rw [p5k24S_apply]; simp [inner3] <;> ring)

end P5K24b

end GoldbergRevisited
