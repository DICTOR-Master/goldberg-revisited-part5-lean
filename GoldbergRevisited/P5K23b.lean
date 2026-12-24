module

public import GoldbergRevisited.P5K23

@[expose] public section

/-!
# Goldberg's 9-XXIII (Koch 9/10-1), a Dirichlet region of the group I4_132, fills space (part 2)

Rows 6 to 11 of the separation check of `p5k23Cert` (module `P5K23`); the certificate checks, and the theorem.
-/

namespace GoldbergRevisited

open Set

section P5K23b


theorem p5k23Cert_row6 : p5k23Cert.sepRow ⟨6, by decide⟩ = true := by decide +kernel

theorem p5k23Cert_row7 : p5k23Cert.sepRow ⟨7, by decide⟩ = true := by decide +kernel

theorem p5k23Cert_row8 : p5k23Cert.sepRow ⟨8, by decide⟩ = true := by decide +kernel

theorem p5k23Cert_row9 : p5k23Cert.sepRow ⟨9, by decide⟩ = true := by decide +kernel

theorem p5k23Cert_row10 : p5k23Cert.sepRow ⟨10, by decide⟩ = true := by decide +kernel

theorem p5k23Cert_row11 : p5k23Cert.sepRow ⟨11, by decide⟩ = true := by decide +kernel

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5k23Cert_check : p5k23Cert.check = true :=
  Cert.check_of_parts p5k23Cert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5k23Cert_reach0, p5k23Cert_reach1, p5k23Cert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 12 := hi
      interval_cases i
      exacts [p5k23Cert_row0, p5k23Cert_row1, p5k23Cert_row2, p5k23Cert_row3, p5k23Cert_row4, p5k23Cert_row5, p5k23Cert_row6, p5k23Cert_row7, p5k23Cert_row8, p5k23Cert_row9, p5k23Cert_row10, p5k23Cert_row11])

/-- **Goldberg's 9-XXIII (Koch 9/10-1)**: the Dirichlet region of the point `(0, 0, 1/4)` in its orbit under I4_132 (234-46, 17 edges) -/
def goldberg9XXIII : Set Space := convexHull ℝ {!₂[(-3/8), (-1/8), (1/8)], !₂[(-3/8), (1/8), (3/8)], !₂[(-1/8), (-1/8), (-1/8)], !₂[(-1/8), (-1/8), (3/8)], !₂[(-1/8), (1/8), (1/8)], !₂[(-1/8), (1/8), (5/8)], !₂[(1/8), (-1/8), (1/8)], !₂[(1/8), (-1/8), (3/8)], !₂[(1/8), (1/8), (1/8)], !₂[(1/8), (1/8), (3/8)]}

theorem p5k23Cert_piece : p5k23Cert.piece = goldberg9XXIII := by
  rw [Cert.piece, hullL, goldberg9XXIII]
  congr 1
  simp only [p5k23Cert, p5k23Corners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **9-XXIII fills space** -/
theorem goldberg9XXIII_fillsSpace : FillsSpace goldberg9XXIII := p5k23Cert_piece ▸ Cert.fillsSpace p5k23Cert_check

/-- the half-turn about the 2-fold axis of the region -/
noncomputable def p5k23M : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, (-1), 0], ![0, 0, (-1)]]
theorem p5k23M_ortho : OrthoR p5k23M := by simp only [OrthoR, p5k23M]; norm_num
noncomputable def p5k23S : Space ≃ᵃⁱ[ℝ] Space := isoR p5k23M p5k23M_ortho !₂[0, 0, (1/2)]
theorem p5k23S_apply (z : Space) : p5k23S z = !₂[0 + (1 * z 0), 0 + ((-1) * z 1), (1/2) + ((-1) * z 2)] := by
  ext i; fin_cases i <;> simp [p5k23S, isoR_coord, p5k23M]
theorem p5k23S_invol (z : Space) : p5k23S (p5k23S z) = z := by
  rw [p5k23S_apply, p5k23S_apply]; ext i; fin_cases i <;> simp <;> ring

set_option maxHeartbeats 4000000 in
theorem p5k23S_sub : p5k23S '' goldberg9XXIII ⊆ goldberg9XXIII := by
  rw [goldberg9XXIII, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p5k23S_apply] <;> norm_num


/-- **Goldberg's 9-XXVIII**: the half of 9-XXIII by the plane `y = 0` through its 2-fold axis (10152-2(10), 19 edges) -/
def goldberg9XXVIII : Set Space := goldberg9XXIII ∩ {z | inner ℝ (!₂[0, 1, 0] : Space) z ≤ 0}

/-- **9-XXVIII fills space**: the half-turn of the region exchanges the two halves -/
theorem goldberg9XXVIII_fillsSpace : FillsSpace goldberg9XXVIII :=
  fillsSpace_half goldberg9XXIII_fillsSpace (by rw [goldberg9XXIII]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (by rw [goldberg9XXIII]; exact convex_convexHull ℝ _) p5k23S
    (image_eq_of_invol p5k23S_invol p5k23S_sub) p5k23S_invol (ne_zero_of_coord 1 (by simp)) 0
    (fun z => by rw [p5k23S_apply]; simp [inner3] <;> ring)

/-- **the further nine-faced space-filler 11124-2(10)**: the half of 9-XXIII by the plane `-2y + z = 1/4` through its 2-fold axis (11124-2(10), 19 edges; not in Goldberg's table; it may occur in Koch's dissertation (1972), which we have not seen) -/
def ennea11124_2_10 : Set Space := goldberg9XXIII ∩ {z | inner ℝ (!₂[0, (-2), 1] : Space) z ≤ (1/4)}

/-- **the half 11124-2(10) fills space**: the half-turn of the region exchanges the two halves -/
theorem ennea11124_2_10_fillsSpace : FillsSpace ennea11124_2_10 :=
  fillsSpace_half goldberg9XXIII_fillsSpace (by rw [goldberg9XXIII]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (by rw [goldberg9XXIII]; exact convex_convexHull ℝ _) p5k23S
    (image_eq_of_invol p5k23S_invol p5k23S_sub) p5k23S_invol (ne_zero_of_coord 1 (by simp)) (1/4)
    (fun z => by rw [p5k23S_apply]; simp [inner3] <;> ring)

end P5K23b

end GoldbergRevisited
