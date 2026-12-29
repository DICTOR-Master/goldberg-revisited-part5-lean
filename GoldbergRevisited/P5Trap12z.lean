module

public import GoldbergRevisited.P4Trap12V
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5KAf  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's trapezoidal honeycomb cell 12-V-0 fills space; 9-XI-0

M. Goldberg, "On the space-filling enneahedra", Geom. Dedicata 12 (1982), Section 2: "The space-filler 12-V-0 is divided into two
parts designated by 9-XI-0" (table: 16 edges, 54-54, 1/2 of 12-V-0).

**The cell** `trap12VZ` (one member): Part IV's trapezoidal honeycomb cell 12-V (plan the isosceles trapezoid `(±3/2, 1), (±1/2, -1)`,
four planes of equal slope through the corners on top, `z = (X - K)·(A - K)/3` at the corner `K` with `A = (0, 1/2)` the circumcentre of
the plan (slope `√10/6`), the same turned over below) with no vertical faces (`T = B = 0`):
12 quadrilaterals, 24 edges, (12)0-68 (exact, `gen_p5_zero.py` of the Part V study, running Part IV's `gen_12v.py`).

* `trap12V_isTilingZ`: 4 motions (layer 1 = the cell and its mirror in `y = 1`; the next layer = layer 1 turned 90 degrees about the
  vertical, its circumcentres over the corners below; period 2 layers) and the lattice (2, -2, 0), (2, 2, 0), (2, -2, 5/3)
  (covolume 40/3 = 4 × the volume 10/3). Far translates are separated by the planes (5, -5, -12), (1, 1, 0), (0, 0, 1), near pairs
  by face planes (generated); the volume by a fan of tetrahedra.
* `goldberg9XI0_fillsSpace`: the half `z ≤ 0`; the half-turn `(x, y, z) ↦ (-x, y, -z)` keeps the cell and exchanges the halves.
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

section TrapezoidalCell

/-- the fourteen corners of the trapezoidal honeycomb cell 12-V-0 -/
def trapPtsZ : Set Space := {!₂[(-3/2), 1, 0], !₂[(-1), 0, (-5/12)], !₂[(-1), 0, (5/12)], !₂[(-1/2), (-1), 0], !₂[0, (-1), (-1/12)], !₂[0, (-1), (1/12)], !₂[0, (1/2), (-5/6)], !₂[0, (1/2), (5/6)], !₂[0, 1, (-3/4)], !₂[0, 1, (3/4)], !₂[(1/2), (-1), 0], !₂[1, 0, (-5/12)], !₂[1, 0, (5/12)], !₂[(3/2), 1, 0]}

/-- **Goldberg's trapezoidal honeycomb cell 12-V-0** (one member) -/
def trap12VZ : Set Space := convexHull ℝ trapPtsZ

theorem isCompact_trap12VZ : IsCompact trap12VZ := by
  unfold trap12VZ trapPtsZ; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

theorem convex_trap12VZ : Convex ℝ trap12VZ := convex_convexHull ℝ _

/-- the lattice -/
noncomputable def trapBZ : Fin 3 → Space := ![!₂[2, (-2), 0], !₂[2, 2, 0], !₂[2, (-2), (5/3)]]

theorem latR_trapBZ (x : Fin 3 → ℤ) : latR trapBZ x =
    !₂[2 * (x 0 : ℝ) + 2 * (x 1 : ℝ) + 2 * (x 2 : ℝ), -2 * (x 0 : ℝ) + 2 * (x 1 : ℝ) - 2 * (x 2 : ℝ), (5/3) * (x 2 : ℝ)] := by
  ext i; fin_cases i <;> simp [latR, trapBZ, Fin.sum_univ_three] <;> ring

def trapM0Z : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

theorem trapM0_orthoZ : OrthoR trapM0Z := by simp only [OrthoR, trapM0Z]; norm_num

noncomputable def trapG0Z : Space ≃ᵃⁱ[ℝ] Space := isoR trapM0Z trapM0_orthoZ !₂[0, 0, 0]

theorem trapG0_applyZ (z : Space) : trapG0Z z = !₂[z 0, z 1, z 2] := by
  ext i; fin_cases i <;> simp [trapG0Z, isoR_coord, trapM0Z] <;> ring

def trapM1Z : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]]

theorem trapM1_orthoZ : OrthoR trapM1Z := by simp only [OrthoR, trapM1Z]; norm_num

noncomputable def trapG1Z : Space ≃ᵃⁱ[ℝ] Space := isoR trapM1Z trapM1_orthoZ !₂[0, 2, 0]

theorem trapG1_applyZ (z : Space) : trapG1Z z = !₂[z 0, -z 1 + 2, z 2] := by
  ext i; fin_cases i <;> simp [trapG1Z, isoR_coord, trapM1Z] <;> ring

def trapM2Z : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]]

theorem trapM2_orthoZ : OrthoR trapM2Z := by simp only [OrthoR, trapM2Z]; norm_num

noncomputable def trapG2Z : Space ≃ᵃⁱ[ℝ] Space := isoR trapM2Z trapM2_orthoZ !₂[1, 1, (5/6)]

theorem trapG2_applyZ (z : Space) : trapG2Z z = !₂[z 1 + 1, -z 0 + 1, z 2 + (5/6)] := by
  ext i; fin_cases i <;> simp [trapG2Z, isoR_coord, trapM2Z] <;> ring

def trapM3Z : Fin 3 → Fin 3 → ℝ := ![![0, -1, 0], ![-1, 0, 0], ![0, 0, 1]]

theorem trapM3_orthoZ : OrthoR trapM3Z := by simp only [OrthoR, trapM3Z]; norm_num

noncomputable def trapG3Z : Space ≃ᵃⁱ[ℝ] Space := isoR trapM3Z trapM3_orthoZ !₂[3, 1, (5/6)]

theorem trapG3_applyZ (z : Space) : trapG3Z z = !₂[-z 1 + 3, -z 0 + 1, z 2 + (5/6)] := by
  ext i; fin_cases i <;> simp [trapG3Z, isoR_coord, trapM3Z] <;> ring

noncomputable def trapFamZ : Fin 4 → Space ≃ᵃⁱ[ℝ] Space := ![trapG0Z, trapG1Z, trapG2Z, trapG3Z]

set_option maxHeartbeats 4000000 in
theorem trapNear_0_0_0Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[0, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 1 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_0_1Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[0, (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 1 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_0_0Z (x : Fin 3 → ℤ) (hx : ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0)) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  by_cases hs : 2 ≤ x 0 ∨ x 0 ≤ -2 ∨ 1 ≤ x 1 ∨ x 1 ≤ -1 ∨ 1 ≤ x 2 ∨ x 2 ≤ -1
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (2 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 10 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 14 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (3/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    rw [hp, hq, hr] at hx
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_0_0_0Z x hp hq hr | exact trapNear_0_0_1Z x hp hq hr | omega

set_option maxHeartbeats 4000000 in
theorem trapNear_0_1_0Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = -1) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-2), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 2 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_1_1Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[0, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 1 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_1_2Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = -1) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[0, (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 1 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_1_3Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[2, (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 2 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_0_1Z (x : Fin 3 → ℤ) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  by_cases hs : 2 ≤ x 0 ∨ x 0 ≤ -1 ∨ 1 ≤ x 1 ∨ x 1 ≤ -2 ∨ 1 ≤ x 2 ∨ x 2 ≤ -1
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (2 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 10 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 14 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (3/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_0_1_0Z x hp hq hr | exact trapNear_0_1_1Z x hp hq hr | exact trapNear_0_1_2Z x hp hq hr | exact trapNear_0_1_3Z x hp hq hr | omega

set_option maxHeartbeats 4000000 in
theorem trapNear_0_2_0Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = -1) (h2 : x 2 = -1) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-3), 1, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (11/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_2_1Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = -1) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), (-3), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_2_2Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = -1) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[0, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 1 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_2_3Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[3, 1, 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (11/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_2_4Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = -1) (h2 : x 2 = -1) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), (-3), (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_2_5Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = -1) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), (-3), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_2_6Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = -1) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[3, 1, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (11/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_2_7Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, (-3), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_0_2Z (x : Fin 3 → ℤ) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  by_cases hs : 2 ≤ x 0 ∨ x 0 ≤ -1 ∨ 1 ≤ x 1 ∨ x 1 ≤ -2 ∨ 1 ≤ x 2 ∨ x 2 ≤ -2
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (2 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 10 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 14 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (3/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_0_2_0Z x hp hq hr | exact trapNear_0_2_1Z x hp hq hr | exact trapNear_0_2_2Z x hp hq hr | exact trapNear_0_2_3Z x hp hq hr | exact trapNear_0_2_4Z x hp hq hr | exact trapNear_0_2_5Z x hp hq hr | exact trapNear_0_2_6Z x hp hq hr | exact trapNear_0_2_7Z x hp hq hr | omega

set_option maxHeartbeats 4000000 in
theorem trapNear_0_3_0Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = -1) (h2 : x 2 = -1) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-3), 1, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (11/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_3_1Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = -1) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-3), 1, 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (11/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_3_2Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = -1) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-3), 1, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (11/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_3_3Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[0, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 1 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_3_4Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = -1) (h2 : x 2 = -1) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-3), 1, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (11/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_3_5Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = -1) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, (-3), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_3_6Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = -1) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[0, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 1 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_3_7Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[3, 1, 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (11/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_3_8Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = -1) (h2 : x 2 = -1) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, (-3), (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_3_9Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = -1) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), (-3), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_3_10Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = -1) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[3, 1, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (11/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_0_3_11Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, (-3), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_0_3Z (x : Fin 3 → ℤ) :
    volume (trapG0Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  by_cases hs : 2 ≤ x 0 ∨ x 0 ≤ -2 ∨ 1 ≤ x 1 ∨ x 1 ≤ -2 ∨ 1 ≤ x 2 ∨ x 2 ≤ -2
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (2 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 10 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 14 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (3/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_0_3_0Z x hp hq hr | exact trapNear_0_3_1Z x hp hq hr | exact trapNear_0_3_2Z x hp hq hr | exact trapNear_0_3_3Z x hp hq hr | exact trapNear_0_3_4Z x hp hq hr | exact trapNear_0_3_5Z x hp hq hr | exact trapNear_0_3_6Z x hp hq hr | exact trapNear_0_3_7Z x hp hq hr | exact trapNear_0_3_8Z x hp hq hr | exact trapNear_0_3_9Z x hp hq hr | exact trapNear_0_3_10Z x hp hq hr | exact trapNear_0_3_11Z x hp hq hr | omega

set_option maxHeartbeats 4000000 in
theorem trapNear_1_0_0Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-2), 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_0_1Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 1) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[0, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 3 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_0_2Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[0, (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_0_3Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[2, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_1_0Z (x : Fin 3 → ℤ) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  by_cases hs : 1 ≤ x 0 ∨ x 0 ≤ -2 ∨ 2 ≤ x 1 ∨ x 1 ≤ -1 ∨ 1 ≤ x 2 ∨ x 2 ≤ -1
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (1 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 20 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (2 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (1/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_1_0_0Z x hp hq hr | exact trapNear_1_0_1Z x hp hq hr | exact trapNear_1_0_2Z x hp hq hr | exact trapNear_1_0_3Z x hp hq hr | omega

set_option maxHeartbeats 4000000 in
theorem trapNear_1_1_0Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-2), 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_1_1Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[0, (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_1_1Z (x : Fin 3 → ℤ) (hx : ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0)) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  by_cases hs : 2 ≤ x 0 ∨ x 0 ≤ -2 ∨ 1 ≤ x 1 ∨ x 1 ≤ -1 ∨ 1 ≤ x 2 ∨ x 2 ≤ -1
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (2 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 20 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (1/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    rw [hp, hq, hr] at hx
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_1_1_0Z x hp hq hr | exact trapNear_1_1_1Z x hp hq hr | omega

set_option maxHeartbeats 4000000 in
theorem trapNear_1_2_0Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = -1) (h2 : x 2 = -1) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-2), 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_2_1Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = -1) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-3), (-1), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_2_2Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = -1) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-2), 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_2_3Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 3, 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_2_4Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = -1) (h2 : x 2 = -1) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-3), (-1), (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_2_5Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = -1) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[0, (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_2_6Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = -1) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 3, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_2_7Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[3, (-1), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_2_8Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = -1) (h2 : x 2 = -1) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[0, (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_2_9Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = -1) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[0, (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_2_10Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = -1) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[3, (-1), (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_2_11Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[0, (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_1_2Z (x : Fin 3 → ℤ) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  by_cases hs : 2 ≤ x 0 ∨ x 0 ≤ -2 ∨ 1 ≤ x 1 ∨ x 1 ≤ -2 ∨ 1 ≤ x 2 ∨ x 2 ≤ -2
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (2 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 20 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (1/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_1_2_0Z x hp hq hr | exact trapNear_1_2_1Z x hp hq hr | exact trapNear_1_2_2Z x hp hq hr | exact trapNear_1_2_3Z x hp hq hr | exact trapNear_1_2_4Z x hp hq hr | exact trapNear_1_2_5Z x hp hq hr | exact trapNear_1_2_6Z x hp hq hr | exact trapNear_1_2_7Z x hp hq hr | exact trapNear_1_2_8Z x hp hq hr | exact trapNear_1_2_9Z x hp hq hr | exact trapNear_1_2_10Z x hp hq hr | exact trapNear_1_2_11Z x hp hq hr | omega

set_option maxHeartbeats 4000000 in
theorem trapNear_1_3_0Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = -1) (h2 : x 2 = -1) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-2), 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_3_1Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = -1) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-3), (-1), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_3_2Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = -1) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-2), 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_3_3Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 3, 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_3_4Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = -1) (h2 : x 2 = -1) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-3), (-1), (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_3_5Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = -1) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[0, (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_3_6Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = -1) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = (-1) := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 3, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_1_3_7Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[3, (-1), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_1_3Z (x : Fin 3 → ℤ) :
    volume (trapG1Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  by_cases hs : 1 ≤ x 0 ∨ x 0 ≤ -2 ∨ 1 ≤ x 1 ∨ x 1 ≤ -2 ∨ 1 ≤ x 2 ∨ x 2 ≤ -2
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (1 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 20 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (7/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (1/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_1_3_0Z x hp hq hr | exact trapNear_1_3_1Z x hp hq hr | exact trapNear_1_3_2Z x hp hq hr | exact trapNear_1_3_3Z x hp hq hr | exact trapNear_1_3_4Z x hp hq hr | exact trapNear_1_3_5Z x hp hq hr | exact trapNear_1_3_6Z x hp hq hr | exact trapNear_1_3_7Z x hp hq hr | omega

set_option maxHeartbeats 4000000 in
theorem trapNear_2_0_0Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 2, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 3 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_0_1Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = 1) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-3), (-1), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (9/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_0_2Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 1) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 2, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 3 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_0_3Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 1) (h2 : x 2 = 1) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 3, 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (29/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_0_4Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-3), (-1), (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-11/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_0_5Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 1) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, (-3), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (17/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_0_6Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 3, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (9/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_0_7Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 1) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 0, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 2 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_2_0Z (x : Fin 3 → ℤ) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  by_cases hs : 1 ≤ x 0 ∨ x 0 ≤ -2 ∨ 2 ≤ x 1 ∨ x 1 ≤ -1 ∨ 2 ≤ x 2 ∨ x 2 ≤ -1
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (1 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 20 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (2 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (9/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (2 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 0 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_2_0_0Z x hp hq hr | exact trapNear_2_0_1Z x hp hq hr | exact trapNear_2_0_2Z x hp hq hr | exact trapNear_2_0_3Z x hp hq hr | exact trapNear_2_0_4Z x hp hq hr | exact trapNear_2_0_5Z x hp hq hr | exact trapNear_2_0_6Z x hp hq hr | exact trapNear_2_0_7Z x hp hq hr | omega

set_option maxHeartbeats 4000000 in
theorem trapNear_2_1_0Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 2, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 3 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_1_1Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = 1) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-3), 1, 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (13/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_1_2Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 1) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 2, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 3 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_1_3Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 1) (h2 : x 2 = 1) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 3, 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (29/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_1_4Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-3), 1, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-7/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_1_5Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 1) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, (-3), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (17/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_1_6Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 3, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (9/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_1_7Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 1) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 0, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 2 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_1_8Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, (-3), (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-3/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_1_9Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 1) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 0, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 2 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_1_10Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 1) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 0, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 2 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_1_11Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 1) (h2 : x 2 = 1) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 0, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 2 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_2_1Z (x : Fin 3 → ℤ) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  by_cases hs : 2 ≤ x 0 ∨ x 0 ≤ -2 ∨ 2 ≤ x 1 ∨ x 1 ≤ -1 ∨ 2 ≤ x 2 ∨ x 2 ≤ -1
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (2 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 20 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (2 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (9/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (2 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 0 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_2_1_0Z x hp hq hr | exact trapNear_2_1_1Z x hp hq hr | exact trapNear_2_1_2Z x hp hq hr | exact trapNear_2_1_3Z x hp hq hr | exact trapNear_2_1_4Z x hp hq hr | exact trapNear_2_1_5Z x hp hq hr | exact trapNear_2_1_6Z x hp hq hr | exact trapNear_2_1_7Z x hp hq hr | exact trapNear_2_1_8Z x hp hq hr | exact trapNear_2_1_9Z x hp hq hr | exact trapNear_2_1_10Z x hp hq hr | exact trapNear_2_1_11Z x hp hq hr | omega

set_option maxHeartbeats 4000000 in
theorem trapNear_2_2_0Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 2, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 3 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_2_1Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 0, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 2 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_2_2Z (x : Fin 3 → ℤ) (hx : ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0)) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  by_cases hs : 2 ≤ x 0 ∨ x 0 ≤ -2 ∨ 1 ≤ x 1 ∨ x 1 ≤ -1 ∨ 1 ≤ x 2 ∨ x 2 ≤ -1
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (2 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 20 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (9/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 0 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    rw [hp, hq, hr] at hx
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_2_2_0Z x hp hq hr | exact trapNear_2_2_1Z x hp hq hr | omega

set_option maxHeartbeats 4000000 in
theorem trapNear_2_3_0Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = -1) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 0, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 0 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_3_1Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 2, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 3 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_3_2Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = -1) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = (-1) := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), (-2), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_2_3_3Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 0, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 2 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_2_3Z (x : Fin 3 → ℤ) :
    volume (trapG2Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  by_cases hs : 1 ≤ x 0 ∨ x 0 ≤ -2 ∨ 1 ≤ x 1 ∨ x 1 ≤ -2 ∨ 1 ≤ x 2 ∨ x 2 ≤ -1
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (1 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 20 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (9/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 0 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_2_3_0Z x hp hq hr | exact trapNear_2_3_1Z x hp hq hr | exact trapNear_2_3_2Z x hp hq hr | exact trapNear_2_3_3Z x hp hq hr | omega

set_option maxHeartbeats 4000000 in
theorem trapNear_3_0_0Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 3, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (1/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_0_1Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = 1) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 0, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_0_2Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 1) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 3, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (1/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_0_3Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 1) (h2 : x 2 = 1) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 3, 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (21/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_0_4Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 0, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_0_5Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 1) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), (-3), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (9/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_0_6Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 3, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (1/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_0_7Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 1) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[3, (-1), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (33/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_0_8Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), (-3), (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-11/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_0_9Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 1) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[3, (-1), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (33/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_0_10Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 1) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[3, (-1), (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (13/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_0_11Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 1) (h2 : x 2 = 1) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[3, 1, 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (37/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_3_0Z (x : Fin 3 → ℤ) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG0Z '' trap12VZ)) = 0 := by
  by_cases hs : 2 ≤ x 0 ∨ x 0 ≤ -2 ∨ 2 ≤ x 1 ∨ x 1 ≤ -1 ∨ 2 ≤ x 2 ∨ x 2 ≤ -1
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (2 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 10 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 14 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (2 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (11/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-3/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (2 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 0 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG0_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_3_0_0Z x hp hq hr | exact trapNear_3_0_1Z x hp hq hr | exact trapNear_3_0_2Z x hp hq hr | exact trapNear_3_0_3Z x hp hq hr | exact trapNear_3_0_4Z x hp hq hr | exact trapNear_3_0_5Z x hp hq hr | exact trapNear_3_0_6Z x hp hq hr | exact trapNear_3_0_7Z x hp hq hr | exact trapNear_3_0_8Z x hp hq hr | exact trapNear_3_0_9Z x hp hq hr | exact trapNear_3_0_10Z x hp hq hr | exact trapNear_3_0_11Z x hp hq hr | omega

set_option maxHeartbeats 4000000 in
theorem trapNear_3_1_0Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 0, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_1_1Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 1) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), (-3), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (9/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_1_2Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 3, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (1/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_1_3Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 1) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[3, 1, 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (37/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_1_4Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), (-3), (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-11/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_1_5Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 1) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[3, (-1), 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (33/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_1_6Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 1) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[3, 1, (-6)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (17/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_1_7Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 1) (h2 : x 2 = 1) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 1 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[3, 1, 6] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (37/2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_3_1Z (x : Fin 3 → ℤ) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG1Z '' trap12VZ)) = 0 := by
  by_cases hs : 2 ≤ x 0 ∨ x 0 ≤ -1 ∨ 2 ≤ x 1 ∨ x 1 ≤ -1 ∨ 2 ≤ x 2 ∨ x 2 ≤ -1
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (2 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 10 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 14 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (2 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (11/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-3/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (2 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 0 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG1_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_3_1_0Z x hp hq hr | exact trapNear_3_1_1Z x hp hq hr | exact trapNear_3_1_2Z x hp hq hr | exact trapNear_3_1_3Z x hp hq hr | exact trapNear_3_1_4Z x hp hq hr | exact trapNear_3_1_5Z x hp hq hr | exact trapNear_3_1_6Z x hp hq hr | exact trapNear_3_1_7Z x hp hq hr | omega

set_option maxHeartbeats 4000000 in
theorem trapNear_3_2_0Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 0, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_2_1Z (x : Fin 3 → ℤ) (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 0 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 2, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 7 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_2_2Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, (-2), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 3 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_2_3Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 1) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 1 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 0, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_3_2Z (x : Fin 3 → ℤ) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG2Z '' trap12VZ)) = 0 := by
  by_cases hs : 2 ≤ x 0 ∨ x 0 ≤ -1 ∨ 2 ≤ x 1 ∨ x 1 ≤ -1 ∨ 1 ≤ x 2 ∨ x 2 ≤ -1
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (2 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 10 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 14 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (2 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (11/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-3/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 0 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG2_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_3_2_0Z x hp hq hr | exact trapNear_3_2_1Z x hp hq hr | exact trapNear_3_2_2Z x hp hq hr | exact trapNear_3_2_3Z x hp hq hr | omega

set_option maxHeartbeats 4000000 in
theorem trapNear_3_3_0Z (x : Fin 3 → ℤ) (h0 : x 0 = -1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = (-1) := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[(-1), 0, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-2) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNear_3_3_1Z (x : Fin 3 → ℤ) (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  have r0 : (x 0 : ℝ) = 1 := by exact_mod_cast h0
  have r1 : (x 1 : ℝ) = 0 := by exact_mod_cast h1
  have r2 : (x 2 : ℝ) = 0 := by exact_mod_cast h2
  simp only [trap12VZ, image_hull, ← convexHull_vadd]
  refine sep_null !₂[1, 0, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 4 ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add, r0, r1, r2] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem trapNull_3_3Z (x : Fin 3 → ℤ) (hx : ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0)) :
    volume (trapG3Z '' trap12VZ ∩ (latR trapBZ x +ᵥ trapG3Z '' trap12VZ)) = 0 := by
  by_cases hs : 2 ≤ x 0 ∨ x 0 ≤ -2 ∨ 1 ≤ x 1 ∨ x 1 ≤ -1 ∨ 1 ≤ x 2 ∨ x 2 ≤ -1
  · simp only [trap12VZ, image_hull, ← convexHull_vadd]
    rcases hs with hc | hc | hc | hc | hc | hc
    · have hr : (2 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[5, (-5), (-12)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 10 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 0 : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-5), 5, 12] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 14 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[1, 1, 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (11/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 1 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[(-1), (-1), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-3/2) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (1 : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
    · have hr : (x 2 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hc
      refine sep_null !₂[0, 0, (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 0 ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ] <;> norm_num
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [trapG3_applyZ, latR_trapBZ, vadd_eq_add] <;> linarith
  · push Not at hs
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hs
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, x 2 = r := ⟨_, rfl⟩
    rw [hp] at s0 s1
    rw [hq] at s2 s3
    rw [hr] at s4 s5
    rw [hp, hq, hr] at hx
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first | exact trapNear_3_3_0Z x hp hq hr | exact trapNear_3_3_1Z x hp hq hr | omega

/-- a fan of tetrahedra from one corner -/
def trapT0Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[0, (-1), (1/12)], !₂[(1/2), (-1), 0], !₂[0, (-1), (-1/12)]}
def trapT1Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[0, (-1), (1/12)], !₂[0, (-1), (-1/12)], !₂[(-1/2), (-1), 0]}
def trapT2Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[(-1/2), (-1), 0], !₂[(-1), 0, (5/12)], !₂[(-3/2), 1, 0]}
def trapT3Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[(-1/2), (-1), 0], !₂[(-3/2), 1, 0], !₂[(-1), 0, (-5/12)]}
def trapT4Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[0, (1/2), (5/6)], !₂[(-1), 0, (5/12)], !₂[(-3/2), 1, 0]}
def trapT5Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[0, (1/2), (5/6)], !₂[(-3/2), 1, 0], !₂[0, 1, (3/4)]}
def trapT6Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[0, (1/2), (-5/6)], !₂[0, 1, (-3/4)], !₂[(-3/2), 1, 0]}
def trapT7Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[0, (1/2), (-5/6)], !₂[(-3/2), 1, 0], !₂[(-1), 0, (-5/12)]}
def trapT8Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[0, (-1), (1/12)], !₂[(1/2), (-1), 0], !₂[1, 0, (5/12)]}
def trapT9Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[0, (-1), (1/12)], !₂[1, 0, (5/12)], !₂[0, (1/2), (5/6)]}
def trapT10Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[(1/2), (-1), 0], !₂[1, 0, (-5/12)], !₂[0, (1/2), (-5/6)]}
def trapT11Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[(1/2), (-1), 0], !₂[0, (1/2), (-5/6)], !₂[0, (-1), (-1/12)]}
def trapT12Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[0, (-1), (1/12)], !₂[0, (1/2), (5/6)], !₂[(-1), 0, (5/12)]}
def trapT13Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[0, (-1), (1/12)], !₂[(-1), 0, (5/12)], !₂[(-1/2), (-1), 0]}
def trapT14Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[0, (-1), (-1/12)], !₂[(-1/2), (-1), 0], !₂[(-1), 0, (-5/12)]}
def trapT15Z : Set Space := convexHull ℝ {!₂[(3/2), 1, 0], !₂[0, (-1), (-1/12)], !₂[(-1), 0, (-5/12)], !₂[0, (1/2), (-5/6)]}

theorem trapN1Z : volume ((trapT0Z) ∩ trapT1Z) = 0 :=
  (sep_null !₂[(-1/3), (1/4), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1/4) (by corners) (by corners))

theorem trapN2Z : volume ((trapT0Z ∪ trapT1Z) ∩ trapT2Z) = 0 :=
  null_union ((sep_null !₂[(-41/24), (11/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-19/16) (by corners) (by corners)))
    (sep_null !₂[(-5/3), (5/3), (-2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-5/6) (by corners) (by corners))

theorem trapN3Z : volume ((trapT0Z ∪ trapT1Z ∪ trapT2Z) ∩ trapT3Z) = 0 :=
  null_union (null_union ((sep_null !₂[(-41/24), (11/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-19/16) (by corners) (by corners)))
    (sep_null !₂[(-5/3), (5/3), (-2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-5/6) (by corners) (by corners)))
    (sep_null !₂[0, 0, (-2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 0 (by corners) (by corners))

theorem trapN4Z : volume ((trapT0Z ∪ trapT1Z ∪ trapT2Z ∪ trapT3Z) ∩ trapT4Z) = 0 :=
  null_union (null_union (null_union ((sep_null !₂[(-41/24), (11/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-19/16) (by corners) (by corners)))
    (sep_null !₂[(-5/3), (5/3), (-2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-5/6) (by corners) (by corners)))
    (sep_null !₂[0, (5/6), 2] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) (by corners) (by corners)))
    (sep_null !₂[0, 0, 2] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 0 (by corners) (by corners))

theorem trapN5Z : volume ((trapT0Z ∪ trapT1Z ∪ trapT2Z ∪ trapT3Z ∪ trapT4Z) ∩ trapT5Z) = 0 :=
  null_union (null_union (null_union (null_union ((sep_null !₂[(-41/24), (11/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-19/16) (by corners) (by corners)))
    (sep_null !₂[(-5/3), (5/3), (-2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-5/6) (by corners) (by corners)))
    (sep_null !₂[0, (5/6), 2] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/6) (by corners) (by corners)))
    (sep_null !₂[0, 0, 2] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 0 (by corners) (by corners)))
    (sep_null !₂[0, (5/2), (3/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/2) (by corners) (by corners))

theorem trapN6Z : volume ((trapT0Z ∪ trapT1Z ∪ trapT2Z ∪ trapT3Z ∪ trapT4Z ∪ trapT5Z) ∩ trapT6Z) = 0 :=
  null_union (null_union (null_union (null_union (null_union ((sep_null !₂[(-41/24), (11/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-19/16) (by corners) (by corners)))
    (sep_null !₂[(-5/3), (5/3), (-2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-5/6) (by corners) (by corners)))
    (sep_null !₂[0, (5/2), (-3/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/2) (by corners) (by corners)))
    (sep_null !₂[0, (5/2), (-3/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/2) (by corners) (by corners)))
    (sep_null !₂[0, (5/2), (-3/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/2) (by corners) (by corners)))
    (sep_null !₂[0, (5/2), (-3/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/2) (by corners) (by corners))

theorem trapN7Z : volume ((trapT0Z ∪ trapT1Z ∪ trapT2Z ∪ trapT3Z ∪ trapT4Z ∪ trapT5Z ∪ trapT6Z) ∩ trapT7Z) = 0 :=
  null_union (null_union (null_union (null_union (null_union (null_union ((sep_null !₂[(-41/24), (11/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-19/16) (by corners) (by corners)))
    (sep_null !₂[(-5/3), (5/3), (-2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-5/6) (by corners) (by corners)))
    (sep_null !₂[0, (5/4), (-3)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/4) (by corners) (by corners)))
    (sep_null !₂[0, (5/4), (-3)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/4) (by corners) (by corners)))
    (sep_null !₂[0, (5/4), (-3)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/4) (by corners) (by corners)))
    (sep_null !₂[0, (5/4), (-3)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/4) (by corners) (by corners)))
    (sep_null !₂[0, (-5/2), (3/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-5/2) (by corners) (by corners))

theorem trapN8Z : volume ((trapT0Z ∪ trapT1Z ∪ trapT2Z ∪ trapT3Z ∪ trapT4Z ∪ trapT5Z ∪ trapT6Z ∪ trapT7Z) ∩ trapT8Z) = 0 :=
  null_union (null_union (null_union (null_union (null_union (null_union (null_union ((sep_null !₂[(1/6), (-1/12), 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (1/6) (by corners) (by corners)))
    (sep_null !₂[(13/8), (-9/8), (9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (21/16) (by corners) (by corners)))
    (sep_null !₂[(41/24), (-11/8), (9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/16) (by corners) (by corners)))
    (sep_null !₂[(41/24), (-11/8), (9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/16) (by corners) (by corners)))
    (sep_null !₂[(41/24), (-11/8), (9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/16) (by corners) (by corners)))
    (sep_null !₂[(41/24), (-11/8), (9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/16) (by corners) (by corners)))
    (sep_null !₂[(41/24), (-11/8), (9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/16) (by corners) (by corners)))
    (sep_null !₂[(41/24), (-11/8), (9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/16) (by corners) (by corners))

theorem trapN9Z : volume ((trapT0Z ∪ trapT1Z ∪ trapT2Z ∪ trapT3Z ∪ trapT4Z ∪ trapT5Z ∪ trapT6Z ∪ trapT7Z ∪ trapT8Z) ∩ trapT9Z) = 0 :=
  null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union ((sep_null !₂[(-11/12), (5/6), (7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-13/24) (by corners) (by corners)))
    (sep_null !₂[(13/8), (-9/8), (9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (21/16) (by corners) (by corners)))
    (sep_null !₂[(41/24), (-11/8), (9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/16) (by corners) (by corners)))
    (sep_null !₂[(41/24), (-11/8), (9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/16) (by corners) (by corners)))
    (sep_null !₂[(41/24), (-11/8), (9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/16) (by corners) (by corners)))
    (sep_null !₂[(41/24), (-11/8), (9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/16) (by corners) (by corners)))
    (sep_null !₂[(41/24), (-11/8), (9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/16) (by corners) (by corners)))
    (sep_null !₂[(41/24), (-11/8), (9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (19/16) (by corners) (by corners)))
    (sep_null !₂[(-3/4), (7/12), (1/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-13/24) (by corners) (by corners))

theorem trapN10Z : volume ((trapT0Z ∪ trapT1Z ∪ trapT2Z ∪ trapT3Z ∪ trapT4Z ∪ trapT5Z ∪ trapT6Z ∪ trapT7Z ∪ trapT8Z ∪ trapT9Z) ∩ trapT10Z) = 0 :=
  null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union ((sep_null !₂[(5/3), (-5/6), (-5/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) (by corners) (by corners)))
    (sep_null !₂[(5/3), (-5/6), (-5/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) (by corners) (by corners)))
    (sep_null !₂[(5/3), (-5/6), (-5/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) (by corners) (by corners)))
    (sep_null !₂[(5/3), (-5/6), (-5/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) (by corners) (by corners)))
    (sep_null !₂[(5/3), (-5/6), (-5/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) (by corners) (by corners)))
    (sep_null !₂[(5/3), (-5/6), (-5/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) (by corners) (by corners)))
    (sep_null !₂[(5/3), (-5/6), (-5/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) (by corners) (by corners)))
    (sep_null !₂[(5/3), (-5/6), (-5/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) (by corners) (by corners)))
    (sep_null !₂[(5/3), (-5/6), (-5/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) (by corners) (by corners)))
    (sep_null !₂[(5/3), (-5/6), (-5/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/3) (by corners) (by corners))

theorem trapN11Z : volume ((trapT0Z ∪ trapT1Z ∪ trapT2Z ∪ trapT3Z ∪ trapT4Z ∪ trapT5Z ∪ trapT6Z ∪ trapT7Z ∪ trapT8Z ∪ trapT9Z ∪ trapT10Z) ∩ trapT11Z) = 0 :=
  null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union ((sep_null !₂[(1/6), (-1/12), (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (1/6) (by corners) (by corners)))
    (sep_null !₂[(3/4), (-5/12), (-7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (17/24) (by corners) (by corners)))
    (sep_null !₂[(25/24), (-25/24), (-5/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (25/48) (by corners) (by corners)))
    (sep_null !₂[(25/24), (-25/24), (-5/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (25/48) (by corners) (by corners)))
    (sep_null !₂[(25/24), (-25/24), (-5/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (25/48) (by corners) (by corners)))
    (sep_null !₂[(25/24), (-25/24), (-5/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (25/48) (by corners) (by corners)))
    (sep_null !₂[(25/24), (-25/24), (-5/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (25/48) (by corners) (by corners)))
    (sep_null !₂[(25/24), (-25/24), (-5/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (25/48) (by corners) (by corners)))
    (sep_null !₂[(1/6), (-1/12), (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (1/6) (by corners) (by corners)))
    (sep_null !₂[(11/12), (-5/6), (-7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (13/24) (by corners) (by corners)))
    (sep_null !₂[(-5/3), (5/6), (5/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-5/3) (by corners) (by corners))

theorem trapN12Z : volume ((trapT0Z ∪ trapT1Z ∪ trapT2Z ∪ trapT3Z ∪ trapT4Z ∪ trapT5Z ∪ trapT6Z ∪ trapT7Z ∪ trapT8Z ∪ trapT9Z ∪ trapT10Z ∪ trapT11Z) ∩ trapT12Z) = 0 :=
  null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union ((sep_null !₂[(-11/12), (5/6), (7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-13/24) (by corners) (by corners)))
    (sep_null !₂[(-1/6), (1/6), 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1/12) (by corners) (by corners)))
    (sep_null !₂[(3/4), (-5/12), (7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (17/24) (by corners) (by corners)))
    (sep_null !₂[0, 0, 2] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 0 (by corners) (by corners)))
    (sep_null !₂[(5/8), (-35/24), (1/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-25/48) (by corners) (by corners)))
    (sep_null !₂[(25/24), (-65/24), (1/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-55/48) (by corners) (by corners)))
    (sep_null !₂[(25/24), (-65/24), (1/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-55/48) (by corners) (by corners)))
    (sep_null !₂[(25/24), (-65/24), (1/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-55/48) (by corners) (by corners)))
    (sep_null !₂[(-13/8), (9/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-21/16) (by corners) (by corners)))
    (sep_null !₂[(-13/8), (9/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-21/16) (by corners) (by corners)))
    (sep_null !₂[(-5/3), (5/6), (5/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-5/3) (by corners) (by corners)))
    (sep_null !₂[(-11/12), (5/6), (7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-13/24) (by corners) (by corners))

theorem trapN13Z : volume ((trapT0Z ∪ trapT1Z ∪ trapT2Z ∪ trapT3Z ∪ trapT4Z ∪ trapT5Z ∪ trapT6Z ∪ trapT7Z ∪ trapT8Z ∪ trapT9Z ∪ trapT10Z ∪ trapT11Z ∪ trapT12Z) ∩ trapT13Z) = 0 :=
  null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union ((sep_null !₂[(-11/12), (5/6), (7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-13/24) (by corners) (by corners)))
    (sep_null !₂[(-1/6), (1/6), 1] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1/12) (by corners) (by corners)))
    (sep_null !₂[(5/6), (-5/6), 3] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/12) (by corners) (by corners)))
    (sep_null !₂[0, 0, 2] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) 0 (by corners) (by corners)))
    (sep_null !₂[(5/6), (-25/12), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-5/6) (by corners) (by corners)))
    (sep_null !₂[(25/24), (-65/24), (1/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-55/48) (by corners) (by corners)))
    (sep_null !₂[(25/24), (-65/24), (1/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-55/48) (by corners) (by corners)))
    (sep_null !₂[(25/24), (-65/24), (1/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-55/48) (by corners) (by corners)))
    (sep_null !₂[(-13/8), (9/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-21/16) (by corners) (by corners)))
    (sep_null !₂[(-13/8), (9/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-21/16) (by corners) (by corners)))
    (sep_null !₂[(-5/3), (5/6), (5/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-5/3) (by corners) (by corners)))
    (sep_null !₂[(-11/12), (5/6), (7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-13/24) (by corners) (by corners)))
    (sep_null !₂[(-3/4), (5/12), (-7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-17/24) (by corners) (by corners))

theorem trapN14Z : volume ((trapT0Z ∪ trapT1Z ∪ trapT2Z ∪ trapT3Z ∪ trapT4Z ∪ trapT5Z ∪ trapT6Z ∪ trapT7Z ∪ trapT8Z ∪ trapT9Z ∪ trapT10Z ∪ trapT11Z ∪ trapT12Z ∪ trapT13Z) ∩ trapT14Z) = 0 :=
  null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union ((sep_null !₂[(-41/24), (11/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-19/16) (by corners) (by corners)))
    (sep_null !₂[(-1/6), (1/6), (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-1/12) (by corners) (by corners)))
    (sep_null !₂[(5/6), (-5/6), (-3)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/12) (by corners) (by corners)))
    (sep_null !₂[(5/6), (-5/6), (-3)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/12) (by corners) (by corners)))
    (sep_null !₂[(5/6), (-5/6), (-3)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (5/12) (by corners) (by corners)))
    (sep_null !₂[(25/24), (-65/24), (1/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-55/48) (by corners) (by corners)))
    (sep_null !₂[(25/24), (-65/24), (1/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-55/48) (by corners) (by corners)))
    (sep_null !₂[(25/24), (-65/24), (1/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-55/48) (by corners) (by corners)))
    (sep_null !₂[(-41/24), (11/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-19/16) (by corners) (by corners)))
    (sep_null !₂[(-41/24), (11/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-19/16) (by corners) (by corners)))
    (sep_null !₂[(-5/3), (5/6), (5/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-5/3) (by corners) (by corners)))
    (sep_null !₂[(-3/4), (5/12), (7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-17/24) (by corners) (by corners)))
    (sep_null !₂[(1/6), (-1/6), (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (1/12) (by corners) (by corners)))
    (sep_null !₂[(1/6), (-1/6), (-1)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (1/12) (by corners) (by corners))

theorem trapN15Z : volume ((trapT0Z ∪ trapT1Z ∪ trapT2Z ∪ trapT3Z ∪ trapT4Z ∪ trapT5Z ∪ trapT6Z ∪ trapT7Z ∪ trapT8Z ∪ trapT9Z ∪ trapT10Z ∪ trapT11Z ∪ trapT12Z ∪ trapT13Z ∪ trapT14Z) ∩ trapT15Z) = 0 :=
  null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union (null_union ((sep_null !₂[(-41/24), (11/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-19/16) (by corners) (by corners)))
    (sep_null !₂[(3/4), (-5/12), (-7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (17/24) (by corners) (by corners)))
    (sep_null !₂[(11/12), (-5/6), (-7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (13/24) (by corners) (by corners)))
    (sep_null !₂[(11/12), (-5/6), (-7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (13/24) (by corners) (by corners)))
    (sep_null !₂[(11/12), (-5/6), (-7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (13/24) (by corners) (by corners)))
    (sep_null !₂[(11/12), (-5/6), (-7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (13/24) (by corners) (by corners)))
    (sep_null !₂[(5/6), (-5/2), 0] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-5/4) (by corners) (by corners)))
    (sep_null !₂[(5/8), (-35/24), (-1/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-25/48) (by corners) (by corners)))
    (sep_null !₂[(-41/24), (11/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-19/16) (by corners) (by corners)))
    (sep_null !₂[(-41/24), (11/8), (-9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-19/16) (by corners) (by corners)))
    (sep_null !₂[(-5/3), (5/6), (5/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-5/3) (by corners) (by corners)))
    (sep_null !₂[(-13/8), (9/8), (9/4)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (-21/16) (by corners) (by corners)))
    (sep_null !₂[(11/12), (-5/6), (-7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (13/24) (by corners) (by corners)))
    (sep_null !₂[(11/12), (-5/6), (-7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (13/24) (by corners) (by corners)))
    (sep_null !₂[(3/4), (-5/12), (-7/2)] (by intro h; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num at this) (17/24) (by corners) (by corners))

theorem trapT0_volZ : ENNReal.ofReal (1/36) ≤ volume trapT0Z := tet_vol (by simp [rdet]; norm_num)

theorem trapT1_volZ : ENNReal.ofReal (1/36) ≤ volume trapT1Z := tet_vol (by simp [rdet]; norm_num)

theorem trapT2_volZ : ENNReal.ofReal (5/12) ≤ volume trapT2Z := tet_vol (by simp [rdet]; norm_num)

theorem trapT3_volZ : ENNReal.ofReal (5/12) ≤ volume trapT3Z := tet_vol (by simp [rdet]; norm_num)

theorem trapT4_volZ : ENNReal.ofReal (5/16) ≤ volume trapT4Z := tet_vol (by simp [rdet]; norm_num)

theorem trapT5_volZ : ENNReal.ofReal (3/16) ≤ volume trapT5Z := tet_vol (by simp [rdet]; norm_num)

theorem trapT6_volZ : ENNReal.ofReal (3/16) ≤ volume trapT6Z := tet_vol (by simp [rdet]; norm_num)

theorem trapT7_volZ : ENNReal.ofReal (5/16) ≤ volume trapT7Z := tet_vol (by simp [rdet]; norm_num)

theorem trapT8_volZ : ENNReal.ofReal (5/72) ≤ volume trapT8Z := tet_vol (by simp [rdet]; norm_num)

theorem trapT9_volZ : ENNReal.ofReal (5/24) ≤ volume trapT9Z := tet_vol (by simp [rdet]; norm_num)

theorem trapT10_volZ : ENNReal.ofReal (25/144) ≤ volume trapT10Z := tet_vol (by simp [rdet]; norm_num)

theorem trapT11_volZ : ENNReal.ofReal (5/48) ≤ volume trapT11Z := tet_vol (by simp [rdet]; norm_num)

theorem trapT12_volZ : ENNReal.ofReal (1/3) ≤ volume trapT12Z := tet_vol (by simp [rdet]; norm_num)

theorem trapT13_volZ : ENNReal.ofReal (1/9) ≤ volume trapT13Z := tet_vol (by simp [rdet]; norm_num)

theorem trapT14_volZ : ENNReal.ofReal (1/9) ≤ volume trapT14Z := tet_vol (by simp [rdet]; norm_num)

theorem trapT15_volZ : ENNReal.ofReal (1/3) ≤ volume trapT15Z := tet_vol (by simp [rdet]; norm_num)

set_option maxHeartbeats 8000000 in
theorem trap12V_volumeZ : ENNReal.ofReal (10/3) ≤ volume trap12VZ := by
  have hsub : trapT0Z ∪ trapT1Z ∪ trapT2Z ∪ trapT3Z ∪ trapT4Z ∪ trapT5Z ∪ trapT6Z ∪ trapT7Z ∪ trapT8Z ∪ trapT9Z ∪ trapT10Z ∪ trapT11Z ∪ trapT12Z ∪ trapT13Z ∪ trapT14Z ∪ trapT15Z ⊆ trap12VZ := by
    refine union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
    · apply convexHull_mono
      intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with hv | hv | hv | hv <;> subst hv <;> simp [trapPtsZ]
  have hs : ∀ (x y : ℝ) (z : ENNReal), ENNReal.ofReal x ≤ z → ENNReal.ofReal (x + y) ≤ z + ENNReal.ofReal y :=
    fun x y z hxz => ENNReal.ofReal_add_le.trans (by gcongr)
  have hsum : ENNReal.ofReal (10/3) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72) + ENNReal.ofReal (5/24) + ENNReal.ofReal (25/144) + ENNReal.ofReal (5/48) + ENNReal.ofReal (1/3) + ENNReal.ofReal (1/9) + ENNReal.ofReal (1/9) + ENNReal.ofReal (1/3) := by
    have e : ((10/3) : ℝ) = (1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72) + (5/24) + (25/144) + (5/48) + (1/3) + (1/9) + (1/9) + (1/3) := by norm_num
    have g1 : ENNReal.ofReal ((1/36)) ≤ ENNReal.ofReal (1/36) := le_rfl
    have g2 : ENNReal.ofReal ((1/36) + (1/36)) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) := hs ((1/36)) (1/36) (ENNReal.ofReal (1/36)) g1
    have g3 : ENNReal.ofReal ((1/36) + (1/36) + (5/12)) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) := hs ((1/36) + (1/36)) (5/12) (ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36)) g2
    have g4 : ENNReal.ofReal ((1/36) + (1/36) + (5/12) + (5/12)) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) := hs ((1/36) + (1/36) + (5/12)) (5/12) (ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12)) g3
    have g5 : ENNReal.ofReal ((1/36) + (1/36) + (5/12) + (5/12) + (5/16)) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) := hs ((1/36) + (1/36) + (5/12) + (5/12)) (5/16) (ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12)) g4
    have g6 : ENNReal.ofReal ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16)) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) := hs ((1/36) + (1/36) + (5/12) + (5/12) + (5/16)) (3/16) (ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16)) g5
    have g7 : ENNReal.ofReal ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16)) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) := hs ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16)) (3/16) (ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16)) g6
    have g8 : ENNReal.ofReal ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16)) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) := hs ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16)) (5/16) (ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16)) g7
    have g9 : ENNReal.ofReal ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72)) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72) := hs ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16)) (5/72) (ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16)) g8
    have g10 : ENNReal.ofReal ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72) + (5/24)) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72) + ENNReal.ofReal (5/24) := hs ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72)) (5/24) (ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72)) g9
    have g11 : ENNReal.ofReal ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72) + (5/24) + (25/144)) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72) + ENNReal.ofReal (5/24) + ENNReal.ofReal (25/144) := hs ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72) + (5/24)) (25/144) (ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72) + ENNReal.ofReal (5/24)) g10
    have g12 : ENNReal.ofReal ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72) + (5/24) + (25/144) + (5/48)) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72) + ENNReal.ofReal (5/24) + ENNReal.ofReal (25/144) + ENNReal.ofReal (5/48) := hs ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72) + (5/24) + (25/144)) (5/48) (ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72) + ENNReal.ofReal (5/24) + ENNReal.ofReal (25/144)) g11
    have g13 : ENNReal.ofReal ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72) + (5/24) + (25/144) + (5/48) + (1/3)) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72) + ENNReal.ofReal (5/24) + ENNReal.ofReal (25/144) + ENNReal.ofReal (5/48) + ENNReal.ofReal (1/3) := hs ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72) + (5/24) + (25/144) + (5/48)) (1/3) (ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72) + ENNReal.ofReal (5/24) + ENNReal.ofReal (25/144) + ENNReal.ofReal (5/48)) g12
    have g14 : ENNReal.ofReal ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72) + (5/24) + (25/144) + (5/48) + (1/3) + (1/9)) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72) + ENNReal.ofReal (5/24) + ENNReal.ofReal (25/144) + ENNReal.ofReal (5/48) + ENNReal.ofReal (1/3) + ENNReal.ofReal (1/9) := hs ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72) + (5/24) + (25/144) + (5/48) + (1/3)) (1/9) (ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72) + ENNReal.ofReal (5/24) + ENNReal.ofReal (25/144) + ENNReal.ofReal (5/48) + ENNReal.ofReal (1/3)) g13
    have g15 : ENNReal.ofReal ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72) + (5/24) + (25/144) + (5/48) + (1/3) + (1/9) + (1/9)) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72) + ENNReal.ofReal (5/24) + ENNReal.ofReal (25/144) + ENNReal.ofReal (5/48) + ENNReal.ofReal (1/3) + ENNReal.ofReal (1/9) + ENNReal.ofReal (1/9) := hs ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72) + (5/24) + (25/144) + (5/48) + (1/3) + (1/9)) (1/9) (ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72) + ENNReal.ofReal (5/24) + ENNReal.ofReal (25/144) + ENNReal.ofReal (5/48) + ENNReal.ofReal (1/3) + ENNReal.ofReal (1/9)) g14
    have g16 : ENNReal.ofReal ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72) + (5/24) + (25/144) + (5/48) + (1/3) + (1/9) + (1/9) + (1/3)) ≤ ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72) + ENNReal.ofReal (5/24) + ENNReal.ofReal (25/144) + ENNReal.ofReal (5/48) + ENNReal.ofReal (1/3) + ENNReal.ofReal (1/9) + ENNReal.ofReal (1/9) + ENNReal.ofReal (1/3) := hs ((1/36) + (1/36) + (5/12) + (5/12) + (5/16) + (3/16) + (3/16) + (5/16) + (5/72) + (5/24) + (25/144) + (5/48) + (1/3) + (1/9) + (1/9)) (1/3) (ENNReal.ofReal (1/36) + ENNReal.ofReal (1/36) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/12) + ENNReal.ofReal (5/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (3/16) + ENNReal.ofReal (5/16) + ENNReal.ofReal (5/72) + ENNReal.ofReal (5/24) + ENNReal.ofReal (25/144) + ENNReal.ofReal (5/48) + ENNReal.ofReal (1/3) + ENNReal.ofReal (1/9) + ENNReal.ofReal (1/9)) g15
    exact (congrArg ENNReal.ofReal e).trans_le g16
  refine hsum.trans (le_trans ?_ (measure_mono hsub))
  exact union_ge (tet_meas _ _ _ _) trapN15Z (union_ge (tet_meas _ _ _ _) trapN14Z (union_ge (tet_meas _ _ _ _) trapN13Z (union_ge (tet_meas _ _ _ _) trapN12Z (union_ge (tet_meas _ _ _ _) trapN11Z (union_ge (tet_meas _ _ _ _) trapN10Z (union_ge (tet_meas _ _ _ _) trapN9Z (union_ge (tet_meas _ _ _ _) trapN8Z (union_ge (tet_meas _ _ _ _) trapN7Z (union_ge (tet_meas _ _ _ _) trapN6Z (union_ge (tet_meas _ _ _ _) trapN5Z (union_ge (tet_meas _ _ _ _) trapN4Z (union_ge (tet_meas _ _ _ _) trapN3Z (union_ge (tet_meas _ _ _ _) trapN2Z (union_ge (tet_meas _ _ _ _) trapN1Z (trapT0_volZ) trapT1_volZ) trapT2_volZ) trapT3_volZ) trapT4_volZ) trapT5_volZ) trapT6_volZ) trapT7_volZ) trapT8_volZ) trapT9_volZ) trapT10_volZ) trapT11_volZ) trapT12_volZ) trapT13_volZ) trapT14_volZ) trapT15_volZ

/-- **the tiling by the trapezoidal honeycomb cell: 4 motions (layers at right angles) and a lattice** -/
theorem trap12V_isTilingZ : IsTiling trap12VZ (fun p : Fin 4 × (Fin 3 → ℤ) =>
    (trapFamZ p.1).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR trapBZ p.2))) := by
  have hdet : rdet (trapBZ 0) (trapBZ 1) (trapBZ 2) = (40/3) := by simp [trapBZ, rdet]; norm_num
  refine tiling_of_cells (b := trapBZ) (by rw [hdet]; norm_num) isCompact_trap12VZ convex_trap12VZ trapFamZ ?_ ?_
  · intro k k' x hkx
    fin_cases k <;> fin_cases k'
    · exact trapNull_0_0Z x (fun ⟨a, b, c⟩ => hkx ⟨rfl, funext fun r => by fin_cases r <;> simp [a, b, c]⟩)
    · exact trapNull_0_1Z x
    · exact trapNull_0_2Z x
    · exact trapNull_0_3Z x
    · exact trapNull_1_0Z x
    · exact trapNull_1_1Z x (fun ⟨a, b, c⟩ => hkx ⟨rfl, funext fun r => by fin_cases r <;> simp [a, b, c]⟩)
    · exact trapNull_1_2Z x
    · exact trapNull_1_3Z x
    · exact trapNull_2_0Z x
    · exact trapNull_2_1Z x
    · exact trapNull_2_2Z x (fun ⟨a, b, c⟩ => hkx ⟨rfl, funext fun r => by fin_cases r <;> simp [a, b, c]⟩)
    · exact trapNull_2_3Z x
    · exact trapNull_3_0Z x
    · exact trapNull_3_1Z x
    · exact trapNull_3_2Z x
    · exact trapNull_3_3Z x (fun ⟨a, b, c⟩ => hkx ⟨rfl, funext fun r => by fin_cases r <;> simp [a, b, c]⟩)
  · rw [hdet, abs_of_pos (by norm_num : ((40/3) : ℝ) > 0)]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, volume_isometry_image]
    have hv := trap12V_volumeZ
    calc ENNReal.ofReal (40/3) ≤ ENNReal.ofReal (10/3) + (ENNReal.ofReal (10/3) + (ENNReal.ofReal (10/3) + (ENNReal.ofReal (10/3) + 0))) := by
          simp only [add_zero]
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
      _ ≤ _ := by gcongr

/-- **Goldberg's trapezoidal honeycomb cell 12-V-0 fills space** -/
theorem trap12V_fillsSpaceZ : FillsSpace trap12VZ := ⟨_, _, trap12V_isTilingZ⟩

def trapReflXZ : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

theorem trapReflX_orthoZ : OrthoR trapReflXZ := by simp only [OrthoR, trapReflXZ]; norm_num

/-- the mirror `x ↦ -x` -/
noncomputable def trapSigXZ : Space ≃ᵃⁱ[ℝ] Space := isoR trapReflXZ trapReflX_orthoZ 0

theorem trapSigX_applyZ (z : Space) : trapSigXZ z = !₂[-z 0, z 1, z 2] := by
  ext i; fin_cases i <;> simp [trapSigXZ, isoR_coord, trapReflXZ]

theorem trapSigX_trapSigXZ (z : Space) : trapSigXZ (trapSigXZ z) = z := by
  rw [trapSigX_applyZ, trapSigX_applyZ]; ext i; fin_cases i <;> simp

set_option maxHeartbeats 4000000 in
theorem trapSigX_trap12VZ : trapSigXZ '' trap12VZ ⊆ trap12VZ := by
  rw [trap12VZ, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [trapSigX_applyZ, trapPtsZ] <;> norm_num

/-- the half-turn about the `y`-axis -/
def p5mYZ : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]]
theorem p5mYZ_ortho : OrthoR p5mYZ := by simp only [OrthoR, p5mYZ]; norm_num
noncomputable def p5sYZ : Space ≃ᵃⁱ[ℝ] Space := isoR p5mYZ p5mYZ_ortho 0
theorem p5sYZ_apply (z : Space) : p5sYZ z = !₂[-z 0, z 1, -z 2] := by
  ext i; fin_cases i <;> simp [p5sYZ, isoR_coord, p5mYZ]
theorem p5sYZ_sY (z : Space) : p5sYZ (p5sYZ z) = z := by
  rw [p5sYZ_apply, p5sYZ_apply]; ext i; fin_cases i <;> simp

set_option maxHeartbeats 4000000 in
theorem p5sYZ_trap : p5sYZ '' trap12VZ ⊆ trap12VZ := by
  rw [trap12VZ, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [trapPtsZ, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [p5sYZ_apply, trapPtsZ] <;> norm_num

/-- **Goldberg's 9-XI-0**: the half `z ≤ 0` of 12-V-0 (54-54) -/
def goldberg9XI0 : Set Space := trap12VZ ∩ {z | inner ℝ (!₂[0, 0, 1] : Space) z ≤ 0}

/-- **9-XI-0 fills space** -/
theorem goldberg9XI0_fillsSpace : FillsSpace goldberg9XI0 := by
  refine fillsSpace_half trap12V_fillsSpaceZ isCompact_trap12VZ convex_trap12VZ p5sYZ (image_eq_of_invol p5sYZ_sY p5sYZ_trap)
    p5sYZ_sY (ne_zero_of_coord 2 (by simp)) 0 ?_
  intro z; rw [p5sYZ_apply]; simp [inner3]

end TrapezoidalCell

end GoldbergRevisited
