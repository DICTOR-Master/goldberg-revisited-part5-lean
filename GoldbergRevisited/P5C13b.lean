module

public import GoldbergRevisited.P5C13
public import GoldbergRevisited.P5C130b  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 13-I, rebuilt from interlocking layers, and its halves fill space (part 2)

Part 2 of the separation check of `p5c13Cert` (module `P5C13`): copies 2 to 3; the certificate checks, the theorem, and the halves.
-/

namespace GoldbergRevisited

open Set

section P5C13b


theorem p5c13Cert_c2_0 : p5c13Cert.sepCell ⟨2, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5c13Cert_c2_1 : p5c13Cert.sepCell ⟨2, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5c13Cert_c2_2 : p5c13Cert.sepCell ⟨2, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5c13Cert_c2_3 : p5c13Cert.sepCell ⟨2, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5c13Cert_row2 : p5c13Cert.sepRow ⟨2, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 4 := hj
  interval_cases j
  exacts [p5c13Cert_c2_0, p5c13Cert_c2_1, p5c13Cert_c2_2, p5c13Cert_c2_3]

theorem p5c13Cert_tet2 : p5c13Cert.tetRow ⟨2, by decide⟩ = true := by decide +kernel

theorem p5c13Cert_c3_0 : p5c13Cert.sepCell ⟨3, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5c13Cert_c3_1 : p5c13Cert.sepCell ⟨3, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5c13Cert_c3_2 : p5c13Cert.sepCell ⟨3, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5c13Cert_c3_3 : p5c13Cert.sepCell ⟨3, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5c13Cert_row3 : p5c13Cert.sepRow ⟨3, by decide⟩ = true := Cert.sepRow_of fun ⟨j, hj⟩ => by
  have hj' : j < 4 := hj
  interval_cases j
  exacts [p5c13Cert_c3_0, p5c13Cert_c3_1, p5c13Cert_c3_2, p5c13Cert_c3_3]

theorem p5c13Cert_tet3 : p5c13Cert.tetRow ⟨3, by decide⟩ = true := by decide +kernel

theorem p5c13_rest_of {c : Cert} (h : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.volOK) = true)
    (ht : c.tetSepOK = true) : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.tetSepOK && c.volOK) = true := by
  simp only [Bool.and_eq_true] at h ⊢
  tauto

theorem p5c13Cert_rest : (p5c13Cert.orthoOK && p5c13Cert.normalsOK && p5c13Cert.detOK && p5c13Cert.tetsIdxOK &&
    p5c13Cert.tetSepOK && p5c13Cert.volOK) = true :=
  p5c13_rest_of p5c13Cert_rest0 (Cert.tetSepOK_of fun ⟨i, hi⟩ => by
    have hi' : i < 4 := hi
    interval_cases i
    exacts [p5c13Cert_tet0, p5c13Cert_tet1, p5c13Cert_tet2, p5c13Cert_tet3])

/-- **the certificate checks** (assembled from its parts, so that each kernel evaluation stays small) -/
theorem p5c13Cert_check : p5c13Cert.check = true :=
  Cert.check_of_parts p5c13Cert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [p5c13Cert_reach0, p5c13Cert_reach1, p5c13Cert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 4 := hi
      interval_cases i
      exacts [p5c13Cert_row0, p5c13Cert_row1, p5c13Cert_row2, p5c13Cert_row3])

/-- **Goldberg's 13-I** (rebuilt from Goldberg's top views; coordinates `(x, y, z/h)`, `h^2 = 1/20`; 1(10)20-1(20), 32 edges) -/
def goldberg13I : Set Space := convexHull ℝ {!₂[(-13/80), (27/80), 0], !₂[(-7/80), (33/80), (-1)], !₂[(-7/80), (33/80), 1], !₂[(-3/50), (3/100), 0], !₂[0, 0, (-1/2)], !₂[0, 0, (1/2)], !₂[(3/100), (3/50), (-1)], !₂[(3/100), (3/50), 1], !₂[(3/50), (-3/100), 0], !₂[(7/80), (47/80), (-1)], !₂[(7/80), (47/80), 1], !₂[(13/80), (53/80), 0], !₂[(27/80), (13/80), (-1)], !₂[(27/80), (13/80), 1], !₂[(33/80), (7/80), 0], !₂[(11/25), (47/100), (-1)], !₂[(11/25), (47/100), 1], !₂[(47/100), (14/25), 0], !₂[(1/2), (1/2), (-1/2)], !₂[(1/2), (1/2), (1/2)], !₂[(53/100), (11/25), 0]}

theorem p5c13Cert_piece : p5c13Cert.piece = goldberg13I := by
  rw [Cert.piece, hullL, goldberg13I]
  congr 1
  simp only [p5c13Cert, p5c13Corners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **13-I fills space** -/
theorem goldberg13I_fillsSpace : FillsSpace goldberg13I := p5c13Cert_piece ▸ Cert.fillsSpace p5c13Cert_check

/-- the vertical mirror `x + y = 1/2` through the centre of the cell -/
noncomputable def p5c13M0 : Fin 3 → Fin 3 → ℝ := ![![0, (-1), 0], ![(-1), 0, 0], ![0, 0, 1]]
theorem p5c13M0_ortho : OrthoR p5c13M0 := by simp only [OrthoR, p5c13M0]; norm_num
noncomputable def p5c13S0 : Space ≃ᵃⁱ[ℝ] Space := isoR p5c13M0 p5c13M0_ortho !₂[(1/2), (1/2), 0]
theorem p5c13S0_apply (z : Space) : p5c13S0 z = !₂[(1/2) + ((-1) * z 1), (1/2) + ((-1) * z 0), 0 + (1 * z 2)] := by
  ext i; fin_cases i <;> simp [p5c13S0, isoR_coord, p5c13M0]
theorem p5c13S0_invol (z : Space) : p5c13S0 (p5c13S0 z) = z := by
  rw [p5c13S0_apply, p5c13S0_apply]; ext i; fin_cases i <;> simp <;> ring

set_option maxHeartbeats 4000000 in
theorem p5c13S0_sub : p5c13S0 '' goldberg13I ⊆ goldberg13I := by
  rw [goldberg13I, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p5c13S0_apply] <;> norm_num

/-- **Goldberg's 9-XVI**: the half of 13-I by the vertical mirror `x + y = 1/2` (630-(14), 21 edges) -/
def goldberg9XVI : Set Space := goldberg13I ∩ {z | inner ℝ (!₂[1, 1, 0] : Space) z ≤ (1/2)}

/-- **9-XVI fills space**: the vertical mirror `x + y = 1/2` maps 13-I to itself and exchanges the two halves -/
theorem goldberg9XVI_fillsSpace : FillsSpace goldberg9XVI :=
  fillsSpace_half goldberg13I_fillsSpace (by rw [goldberg13I]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (by rw [goldberg13I]; exact convex_convexHull ℝ _) p5c13S0
    (image_eq_of_invol p5c13S0_invol p5c13S0_sub) p5c13S0_invol (ne_zero_of_coord 0 (by simp)) (1/2)
    (fun z => by rw [p5c13S0_apply]; simp [inner3] <;> ring)

/-- the horizontal mirror `z = 0` through the centre of the cell -/
noncomputable def p5c13M1 : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, (-1)]]
theorem p5c13M1_ortho : OrthoR p5c13M1 := by simp only [OrthoR, p5c13M1]; norm_num
noncomputable def p5c13S1 : Space ≃ᵃⁱ[ℝ] Space := isoR p5c13M1 p5c13M1_ortho !₂[0, 0, 0]
theorem p5c13S1_apply (z : Space) : p5c13S1 z = !₂[0 + (1 * z 0), 0 + (1 * z 1), 0 + ((-1) * z 2)] := by
  ext i; fin_cases i <;> simp [p5c13S1, isoR_coord, p5c13M1]
theorem p5c13S1_invol (z : Space) : p5c13S1 (p5c13S1 z) = z := by
  rw [p5c13S1_apply, p5c13S1_apply]; ext i; fin_cases i <;> simp <;> ring

set_option maxHeartbeats 4000000 in
theorem p5c13S1_sub : p5c13S1 '' goldberg13I ⊆ goldberg13I := by
  rw [goldberg13I, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p5c13S1_apply] <;> norm_num

/-- **Goldberg's 9-XV**: the half of 13-I by the horizontal mirror `z = 0` (10512-(14), 21 edges) -/
def goldberg9XV : Set Space := goldberg13I ∩ {z | inner ℝ (!₂[0, 0, 1] : Space) z ≤ 0}

/-- **9-XV fills space**: the horizontal mirror `z = 0` maps 13-I to itself and exchanges the two halves -/
theorem goldberg9XV_fillsSpace : FillsSpace goldberg9XV :=
  fillsSpace_half goldberg13I_fillsSpace (by rw [goldberg13I]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (by rw [goldberg13I]; exact convex_convexHull ℝ _) p5c13S1
    (image_eq_of_invol p5c13S1_invol p5c13S1_sub) p5c13S1_invol (ne_zero_of_coord 2 (by simp)) 0
    (fun z => by rw [p5c13S1_apply]; simp [inner3] <;> ring)

end P5C13b

end GoldbergRevisited
