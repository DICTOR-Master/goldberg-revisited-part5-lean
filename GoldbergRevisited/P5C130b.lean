module

public import GoldbergRevisited.P5C130

@[expose] public section

/-!
# Goldberg's 13-I-0, rebuilt from interlocking layers, and its halves fill space (part 2)

Part 2 of the separation check of `p5c130Cert` (module `P5C130`): copies 2 to 3; the certificate checks, the theorem, and the halves.
-/

namespace GoldbergRevisited

open Set

section P5C130b


theorem p5c130Cert_c2_3 : p5c130Cert.sepCell ⟨2, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_row2 : p5c130Cert.sepRow ⟨2, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 4 := hj
  interval_cases j
  exacts [p5c130Cert_c2_0, p5c130Cert_c2_1, p5c130Cert_c2_2, p5c130Cert_c2_3]

theorem p5c130Cert_tet2 : p5c130Cert.tetRow ⟨2, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_c3_0 : p5c130Cert.sepCell ⟨3, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_c3_1 : p5c130Cert.sepCell ⟨3, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_c3_2 : p5c130Cert.sepCell ⟨3, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_c3_3 : p5c130Cert.sepCell ⟨3, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5c130Cert_row3 : p5c130Cert.sepRow ⟨3, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 4 := hj
  interval_cases j
  exacts [p5c130Cert_c3_0, p5c130Cert_c3_1, p5c130Cert_c3_2, p5c130Cert_c3_3]

theorem p5c130Cert_tet3 : p5c130Cert.tetRow ⟨3, by decide⟩ = true := by decide +kernel

theorem p5c130_rest_of {c : Cert} (h : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.volOK) = true)
    (ht : c.tetSepOK = true) : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.tetSepOK && c.volOK) = true := by
  simp only [Bool.and_eq_true] at h ⊢
  tauto

theorem p5c130Cert_rest : (p5c130Cert.orthoOK && p5c130Cert.normalsOK && p5c130Cert.detOK && p5c130Cert.tetsIdxOK &&
    p5c130Cert.tetSepOK && p5c130Cert.volOK) = true :=
  p5c130_rest_of p5c130Cert_rest0 (Cert.tetSepOK_of fun ⟨i, hi⟩ => by
    have hi' : i < 4 := hi
    interval_cases i
    exacts [p5c130Cert_tet0, p5c130Cert_tet1, p5c130Cert_tet2, p5c130Cert_tet3])

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5c130Cert_check : p5c130Cert.check = true :=
  Cert.check_of_parts p5c130Cert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5c130Cert_reach0, p5c130Cert_reach1, p5c130Cert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 4 := hi
      interval_cases i
      exacts [p5c130Cert_row0, p5c130Cert_row1, p5c130Cert_row2, p5c130Cert_row3])

/-- **Goldberg's 13-I-0** (rebuilt from Goldberg's top views; coordinates `(x, y, z/h)`, `h^2 = 1/4`; 850-3(16), 30 edges) -/
def goldberg13I0 : Set Space := convexHull ℝ {!₂[(-1/3), (1/6), 0], !₂[(-3/10), (1/10), 0], !₂[0, 0, (-1/2)], !₂[0, 0, (1/2)], !₂[0, (1/2), (-1)], !₂[0, (1/2), 1], !₂[(1/10), (3/10), (-1)], !₂[(1/10), (3/10), 1], !₂[(1/6), (1/3), (-1)], !₂[(1/6), (1/3), 1], !₂[(1/5), (2/5), (-1)], !₂[(1/5), (2/5), 1], !₂[(3/10), (-1/10), 0], !₂[(1/3), (5/6), 0], !₂[(2/5), (4/5), 0], !₂[(1/2), 0, 0], !₂[(1/2), (1/2), (-1/2)], !₂[(1/2), (1/2), (1/2)], !₂[(3/5), (1/5), 0]}

theorem p5c130Cert_piece : p5c130Cert.piece = goldberg13I0 := by
  rw [Cert.piece, hullL, goldberg13I0]
  congr 1
  simp only [p5c130Cert, p5c130Corners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **13-I-0 fills space** -/
theorem goldberg13I0_fillsSpace : FillsSpace goldberg13I0 := p5c130Cert_piece ▸ Cert.fillsSpace p5c130Cert_check

/-- the vertical mirror `x + y = 1/2` through the centre of the cell -/
noncomputable def p5c130M0 : Fin 3 → Fin 3 → ℝ := ![![0, (-1), 0], ![(-1), 0, 0], ![0, 0, 1]]
theorem p5c130M0_ortho : OrthoR p5c130M0 := by simp only [OrthoR, p5c130M0]; norm_num
noncomputable def p5c130S0 : Space ≃ᵃⁱ[ℝ] Space := isoR p5c130M0 p5c130M0_ortho !₂[(1/2), (1/2), 0]
theorem p5c130S0_apply (z : Space) : p5c130S0 z = !₂[(1/2) + ((-1) * z 1), (1/2) + ((-1) * z 0), 0 + (1 * z 2)] := by
  ext i; fin_cases i <;> simp [p5c130S0, isoR_coord, p5c130M0]
theorem p5c130S0_invol (z : Space) : p5c130S0 (p5c130S0 z) = z := by
  rw [p5c130S0_apply, p5c130S0_apply]; ext i; fin_cases i <;> simp <;> ring

set_option maxHeartbeats 4000000 in
theorem p5c130S0_sub : p5c130S0 '' goldberg13I0 ⊆ goldberg13I0 := by
  rw [goldberg13I0, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p5c130S0_apply] <;> norm_num

/-- **Goldberg's 9-XIV**: the half of 13-I-0 by the vertical mirror `x + y = 1/2` (513-2(10), 19 edges) -/
def goldberg9XIV : Set Space := goldberg13I0 ∩ {z | inner ℝ (!₂[1, 1, 0] : Space) z ≤ (1/2)}

/-- **9-XIV fills space**: the vertical mirror `x + y = 1/2` maps 13-I-0 to itself and exchanges the two halves -/
theorem goldberg9XIV_fillsSpace : FillsSpace goldberg9XIV :=
  fillsSpace_half goldberg13I0_fillsSpace (by rw [goldberg13I0]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (by rw [goldberg13I0]; exact convex_convexHull ℝ _) p5c130S0
    (image_eq_of_invol p5c130S0_invol p5c130S0_sub) p5c130S0_invol (ne_zero_of_coord 0 (by simp)) (1/2)
    (fun z => by rw [p5c130S0_apply]; simp [inner3] <;> ring)

/-- the horizontal mirror `z = 0` through the centre of the cell -/
noncomputable def p5c130M1 : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, (-1)]]
theorem p5c130M1_ortho : OrthoR p5c130M1 := by simp only [OrthoR, p5c130M1]; norm_num
noncomputable def p5c130S1 : Space ≃ᵃⁱ[ℝ] Space := isoR p5c130M1 p5c130M1_ortho !₂[0, 0, 0]
theorem p5c130S1_apply (z : Space) : p5c130S1 z = !₂[0 + (1 * z 0), 0 + (1 * z 1), 0 + ((-1) * z 2)] := by
  ext i; fin_cases i <;> simp [p5c130S1, isoR_coord, p5c130M1]
theorem p5c130S1_invol (z : Space) : p5c130S1 (p5c130S1 z) = z := by
  rw [p5c130S1_apply, p5c130S1_apply]; ext i; fin_cases i <;> simp <;> ring

set_option maxHeartbeats 4000000 in
theorem p5c130S1_sub : p5c130S1 '' goldberg13I0 ⊆ goldberg13I0 := by
  rw [goldberg13I0, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p5c130S1_apply] <;> norm_num

/-- **Goldberg's 9-XIII**: the half of 13-I-0 by the horizontal mirror `z = 0` (10413-1(12), 20 edges) -/
def goldberg9XIII : Set Space := goldberg13I0 ∩ {z | inner ℝ (!₂[0, 0, 1] : Space) z ≤ 0}

/-- **9-XIII fills space**: the horizontal mirror `z = 0` maps 13-I-0 to itself and exchanges the two halves -/
theorem goldberg9XIII_fillsSpace : FillsSpace goldberg9XIII :=
  fillsSpace_half goldberg13I0_fillsSpace (by rw [goldberg13I0]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (by rw [goldberg13I0]; exact convex_convexHull ℝ _) p5c130S1
    (image_eq_of_invol p5c130S1_invol p5c130S1_sub) p5c130S1_invol (ne_zero_of_coord 2 (by simp)) 0
    (fun z => by rw [p5c130S1_apply]; simp [inner3] <;> ring)

end P5C130b

end GoldbergRevisited
