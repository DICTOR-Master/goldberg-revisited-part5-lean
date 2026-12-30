module

public import Mathlib
public import GoldbergRevisited.Statement5
public import GoldbergRevisited.P4Entry
public import GoldbergRevisited.P5Entry
public import GoldbergRevisited.P5Tri30f

@[expose] public section

/-!
# Goldberg Revisited, Part V: Goldberg's space-filling enneahedra fill space (proofs)

Each theorem of `Challenge.lean`, stated word for word, proved from the library (`GoldbergRevisited/P5*.lean`, on the Part III
and Part IV parents). The frame `hexF`, the stretch `pcMap` and the map `p5E` of the library are the functions `hexMap`,
`stretch111` and `planarMap` of the statements (`P4Entry.lean`, `P5Entry.lean`). The table facts are decided by the kernel.
-/

namespace GoldbergRevisited

open Set

namespace Enneahedra

theorem goldberg9I1_fillsSpace : FillsSpace goldberg9I1 := by
  exact _root_.GoldbergRevisited.goldberg9I1_fillsSpace

theorem goldberg9I2_fillsSpace : FillsSpace goldberg9I2 := by
  exact _root_.GoldbergRevisited.goldberg9I2_fillsSpace

theorem goldberg9I3_fillsSpace : FillsSpace goldberg9I3 := by
  exact _root_.GoldbergRevisited.goldberg9I3_fillsSpace

theorem goldberg9II_fillsSpace (lam : ℝ) (hl : 0 < lam) : FillsSpace (goldberg9II lam) := by
  have h := _root_.GoldbergRevisited.goldberg9II_fillsSpace lam hl
  rw [_root_.GoldbergRevisited.goldberg9II, pcMap_image] at h
  exact h

theorem goldberg9II0_fillsSpace (lam : ℝ) (hl : 0 < lam) : FillsSpace (goldberg9II0 lam) := by
  have h := _root_.GoldbergRevisited.goldberg9II0_fillsSpace lam hl
  rw [_root_.GoldbergRevisited.goldberg9II0, pcMap_image] at h
  exact h

theorem goldberg9III_fillsSpace {w b c L dx : ℝ} (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) : FillsSpace (goldberg9III w b c L dx) := by
  exact _root_.GoldbergRevisited.goldberg9III_fillsSpace hw hb hc hL

theorem goldberg9IV_fillsSpace : FillsSpace goldberg9IV := by
  exact _root_.GoldbergRevisited.goldberg9IV_fillsSpace

theorem goldberg9V_fillsSpace : FillsSpace goldberg9V := by
  exact _root_.GoldbergRevisited.goldberg9V_fillsSpace

theorem goldberg9VI_fillsSpace : FillsSpace goldberg9VI := by
  exact _root_.GoldbergRevisited.goldberg9VI_fillsSpace

theorem goldberg9VII_fillsSpace : FillsSpace goldberg9VII := by
  exact _root_.GoldbergRevisited.goldberg9VII_fillsSpace

theorem goldberg9VIII_fillsSpace : FillsSpace goldberg9VIII := by
  exact _root_.GoldbergRevisited.goldberg9VIII_fillsSpace

theorem goldberg9IX_fillsSpace : FillsSpace goldberg9IX := by
  have h := _root_.GoldbergRevisited.goldberg9IX_fillsSpace
  rw [_root_.GoldbergRevisited.goldberg9IX, hexF_image] at h
  exact h

theorem goldberg9IX0_fillsSpace : FillsSpace goldberg9IX0 := by
  have h := _root_.GoldbergRevisited.goldberg9IX0_fillsSpace
  rw [_root_.GoldbergRevisited.goldberg9IX0, hexF_image] at h
  exact h

theorem goldberg9X_fillsSpace {a b u w L : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hw : 0 < w) (hL : 0 ≤ L) : FillsSpace (goldberg9X a b u w L) := by
  exact _root_.GoldbergRevisited.goldberg9X_fillsSpace ha hb hu hw hL

theorem goldberg9X1_fillsSpace {a b u w L : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hw : 0 < w) (hL : 0 ≤ L) : FillsSpace (goldberg9X1 a b u w L) := by
  exact _root_.GoldbergRevisited.goldberg9X1_fillsSpace ha hb hu hw hL

theorem goldberg9XI0_fillsSpace : FillsSpace goldberg9XI0 := by
  exact _root_.GoldbergRevisited.goldberg9XI0_fillsSpace

theorem goldberg9XI1_fillsSpace : FillsSpace goldberg9XI1 := by
  exact _root_.GoldbergRevisited.goldberg9XI1_fillsSpace

theorem goldberg9XI2_fillsSpace : FillsSpace goldberg9XI2 := by
  exact _root_.GoldbergRevisited.goldberg9XI2_fillsSpace

theorem goldberg9XII_fillsSpace {u L p q : ℝ} (hu : 0 < u) (hL : 0 ≤ L) (hp : p ≠ 0) (hq : q ≠ 0) : FillsSpace (goldberg9XII u L p q) := by
  have hpq : p * q - (-p) * q ≠ 0 := by
    rw [show p * q - (-p) * q = 2 * (p * q) by ring]; exact mul_ne_zero two_ne_zero (mul_ne_zero hp hq)
  have h := _root_.GoldbergRevisited.goldberg9XII_fillsSpace hu hL hpq
  rw [_root_.GoldbergRevisited.goldberg9XII, _root_.GoldbergRevisited.rhomb12, p5E_image] at h
  exact h

theorem goldberg13I_fillsSpace : FillsSpace goldberg13I := by
  exact _root_.GoldbergRevisited.goldberg13I_fillsSpace

theorem goldberg13I0_fillsSpace : FillsSpace goldberg13I0 := by
  exact _root_.GoldbergRevisited.goldberg13I0_fillsSpace

theorem goldberg9XIII_fillsSpace : FillsSpace goldberg9XIII := by
  exact _root_.GoldbergRevisited.goldberg9XIII_fillsSpace

theorem goldberg9XIV_fillsSpace : FillsSpace goldberg9XIV := by
  exact _root_.GoldbergRevisited.goldberg9XIV_fillsSpace

theorem goldberg9XV_fillsSpace : FillsSpace goldberg9XV := by
  exact _root_.GoldbergRevisited.goldberg9XV_fillsSpace

theorem goldberg9XVI_fillsSpace : FillsSpace goldberg9XVI := by
  exact _root_.GoldbergRevisited.goldberg9XVI_fillsSpace

theorem goldberg9XVII_fillsSpace {a : ℝ} (ha : 0 < a) : FillsSpace (Octahedra.stretch111 a '' goldberg9XVII) := by
  exact _root_.GoldbergRevisited.goldberg9XVII_stretch_fillsSpace ha

theorem goldberg9XVIII_fillsSpace {a : ℝ} (ha : 0 < a) : FillsSpace (Octahedra.stretch111 a '' goldberg9XVIII) := by
  exact _root_.GoldbergRevisited.goldberg9XVIII_stretch_fillsSpace ha

theorem goldberg9XIX_fillsSpace : FillsSpace goldberg9XIX := by
  exact _root_.GoldbergRevisited.goldberg9XIX_fillsSpace

theorem goldberg9XX_fillsSpace : FillsSpace goldberg9XX := by
  exact _root_.GoldbergRevisited.goldberg9XX_fillsSpace

theorem goldberg9XXI_fillsSpace : FillsSpace goldberg9XXI := by
  exact _root_.GoldbergRevisited.goldberg9XXI_fillsSpace

theorem goldberg9XXI1_fillsSpace : FillsSpace goldberg9XXI1 := by
  exact _root_.GoldbergRevisited.goldberg9XXI1_fillsSpace

theorem goldberg9XXII_fillsSpace : FillsSpace goldberg9XXII := by
  exact _root_.GoldbergRevisited.goldberg9XXII_fillsSpace

theorem goldberg9XXII1_fillsSpace : FillsSpace goldberg9XXII1 := by
  exact _root_.GoldbergRevisited.goldberg9XXII1_fillsSpace

theorem goldberg10XXIII_fillsSpace : FillsSpace goldberg10XXIII := by
  exact _root_.GoldbergRevisited.goldberg10XXIII_fillsSpace

theorem goldberg8XXXIX_fillsSpace : FillsSpace goldberg8XXXIX := by
  exact _root_.GoldbergRevisited.goldberg8XXXIX_fillsSpace

theorem goldberg9XXX_fillsSpace {a : ℝ} (ha : 0 < a) : FillsSpace (Octahedra.stretch111 a '' goldberg9XXX) := by
  exact _root_.GoldbergRevisited.goldberg9XXX_stretch_fillsSpace ha

theorem goldberg9XXXf_fillsSpace {f a : ℝ} (hf0 : 0 < f) (hf1 : f < 1 / 2) (ha : 0 < a) : FillsSpace (Octahedra.stretch111 a '' goldberg9XXXf f) := by
  exact _root_.GoldbergRevisited.goldberg9XXXf_stretch_fillsSpace hf0 hf1.le ha

theorem goldberg9XXXf_quarter : goldberg9XXXf (1 / 4) = goldberg9XXX := by
  exact _root_.GoldbergRevisited.goldberg9XXXf_quarter

theorem goldberg9XXXf_control : goldberg9XXXf (1 / 3) ≠ goldberg9XXX := by
  exact _root_.GoldbergRevisited.goldberg9XXXf_control

theorem goldberg9XXIII_fillsSpace : FillsSpace goldberg9XXIII := by
  exact _root_.GoldbergRevisited.goldberg9XXIII_fillsSpace

theorem goldberg9XXIV_fillsSpace : FillsSpace goldberg9XXIV := by
  exact _root_.GoldbergRevisited.goldberg9XXIV_fillsSpace

theorem goldberg9XXV_fillsSpace : FillsSpace goldberg9XXV := by
  exact _root_.GoldbergRevisited.goldberg9XXV_fillsSpace

theorem goldberg9XXVI_fillsSpace : FillsSpace goldberg9XXVI := by
  exact _root_.GoldbergRevisited.goldberg9XXVI_fillsSpace

theorem goldberg9XXVII_fillsSpace : FillsSpace goldberg9XXVII := by
  exact _root_.GoldbergRevisited.goldberg9XXVII_fillsSpace

theorem goldberg9XXVIII_fillsSpace : FillsSpace goldberg9XXVIII := by
  exact _root_.GoldbergRevisited.goldberg9XXVIII_fillsSpace

theorem goldberg9XXIX_fillsSpace : FillsSpace goldberg9XXIX := by
  exact _root_.GoldbergRevisited.goldberg9XXIX_fillsSpace

theorem further_fillsSpace : FillsSpace ennea11124_2_10 ∧ FillsSpace ennea10053_119 ∧ FillsSpace ennea153_127 := by
  exact ⟨_root_.GoldbergRevisited.ennea11124_2_10_fillsSpace, _root_.GoldbergRevisited.ennea10053_119_fillsSpace, _root_.GoldbergRevisited.ennea153_127_fillsSpace⟩

theorem p5Table_length : p5Table.length = 41 := by
  decide +kernel

theorem p5Table_rows : ∀ r ∈ p5Table, r.2.1.sum = 9 ∧ p5wsum r.2.1 = 2 * r.1 ∧ r.2.2.1.sum + 7 = r.1 ∧ p5wsum r.2.2.1 = 2 * r.1 := by
  decide +kernel

theorem p5Table_bruckner : ∀ r ∈ p5Table, r.2.2.2 = true → r.2.2.1 = [14] := by
  decide +kernel

theorem p5Table_formulas : (p5Table.map fun r => (r.2.1, r.2.2.1)).dedup.length = 31 := by
  decide +kernel

theorem p5Table_formulas_ne_thirty : (p5Table.map fun r => (r.2.1, r.2.2.1)).dedup.length ≠ 30 := by
  decide +kernel

theorem p5_control_edges : p5wsum [0, 3, 6] ≠ 2 * 22 := by
  decide +kernel

end Enneahedra

end GoldbergRevisited
