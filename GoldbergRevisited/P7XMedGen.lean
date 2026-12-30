module

public import GoldbergRevisited.P7Quad

@[expose] public section

/-!
# 12-X and 12-X-0 on the median (Part VII): two general lemmas

Vendored for Part V from the Part VII entry (goldberg-revisited-part7-lean, branch `v2-twelve-x`, commit 459fe6e; DICTO with Claude
Code): declarations and proofs unchanged, only the import lines adapted to this repository.

* `isTiling_of_groups`: **a tiling whose tiles fall into groups gives a tiling by the unions.** If the copies `g i '' P` tile
  space, the index set is matched one to one with pairs `(k, j)` (`k` a group, `j` in a finite set `J`), and for each group the
  union of its members is an isometric copy `h k '' K` of a convex body `K`, then the copies `h k '' K` tile space. Stated for
  the entry's own `IsTiling`; nothing about the shapes is used beyond `IsTiling`.
* `hull_cut_mirror`: **the cut of a hull by the mirror plane of its corners.** If the corners on the far side of the plane
  `n · z = d` are the mirror images of corners on the near side, the crossing points need no weights: each is a convex
  combination of the feet (projections on the plane) of two near corners. So `hull V ∩ {n · z ≤ d} = hull U` follows from `U`
  lying in the cut, the near corners lying in `hull U`, and their feet lying in `hull U` (`hull_cut`, `P4CutCert.lean`).
-/

namespace GoldbergRevisited

open Set MeasureTheory

section P7XMedGen

/-- **a tiling whose tiles fall into groups gives a tiling by the unions** -/
theorem isTiling_of_groups {ι κ J : Type} [Finite J] {P K : Set Space} {g : ι → Space ≃ᵃⁱ[ℝ] Space}
    {h : κ → Space ≃ᵃⁱ[ℝ] Space} (e : κ × J → ι) (he : Function.Bijective e) (j0 : J) (hK : IsConvexBody K)
    (hu : ∀ k, h k '' K = ⋃ j, g (e (k, j)) '' P) (ht : IsTiling P g) : IsTiling K h := by
  obtain ⟨hP, hι, hcov, hdis, hfin⟩ := ht
  refine ⟨hK, ?_, ?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun k : κ => e (k, j0)) := fun a b hab => congrArg Prod.fst (he.1 hab)
    exact hinj.countable
  · rw [eq_univ_iff_forall]
    intro z
    have hz : z ∈ ⋃ i, g i '' P := by rw [hcov]; exact mem_univ z
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨⟨k, j⟩, rfl⟩ := he.2 i
    exact mem_iUnion.2 ⟨k, by rw [hu]; exact mem_iUnion.2 ⟨j, hi⟩⟩
  · intro k k' hkk'
    rw [Set.disjoint_iff_inter_eq_empty]
    have hopen : IsOpen (interior (h k '' K) ∩ interior (h k' '' K)) := isOpen_interior.inter isOpen_interior
    rw [← hopen.measure_eq_zero_iff volume]
    have hsub : interior (h k '' K) ∩ interior (h k' '' K) ⊆
        ⋃ j, ⋃ j', g (e (k, j)) '' P ∩ g (e (k', j')) '' P := by
      intro z ⟨h1, h2⟩
      have h1' := interior_subset h1
      have h2' := interior_subset h2
      rw [hu] at h1' h2'
      obtain ⟨j, hj⟩ := mem_iUnion.1 h1'
      obtain ⟨j', hj'⟩ := mem_iUnion.1 h2'
      exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨j', hj, hj'⟩⟩
    refine measure_mono_null hsub (measure_iUnion_null fun j => measure_iUnion_null fun j' => ?_)
    have hne : e (k, j) ≠ e (k', j') := fun hc => hkk' (congrArg Prod.fst (he.1 hc))
    have hconv : ∀ i, Convex ℝ (g i '' P) := fun i => by
      have := hP.2.1.affine_image ((g i).toAffineEquiv.toAffineMap)
      simpa using this
    have hcl : ∀ i, IsClosed (g i '' P) := fun i => (hP.1.image (g i).continuous).isClosed
    refine volume_eq_zero_of_interior_eq_empty ((hconv _).inter (hconv _)) ((hcl _).inter (hcl _)) ?_
    rw [interior_inter]
    exact Set.disjoint_iff_inter_eq_empty.1 (hdis hne)
  · intro B hB
    let e' := Equiv.ofBijective e he
    refine ((hfin B hB).image (fun i => (e'.symm i).1)).subset ?_
    rintro k ⟨z, hz, hzB⟩
    rw [hu] at hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    refine ⟨e (k, j), ⟨z, hj, hzB⟩, ?_⟩
    show (e'.symm (e' (k, j))).1 = k
    rw [Equiv.symm_apply_apply]

/-- **the cut of a hull by the mirror plane of its corners**: the far corners are mirror images of near ones, so each crossing
point is a convex combination of the feet of two near corners -/
theorem hull_cut_mirror {n m : ℕ} (V : Fin n → Space) (U : Fin m → Space) (nr : Space) (d : ℝ) (below : Fin n → Bool)
    (hb : ∀ i, below i = true → lin3 nr (V i) ≤ d) (ha : ∀ i, below i = false → d < lin3 nr (V i))
    (hU : ∀ k, U k ∈ convexHull ℝ (Set.range V) ∧ lin3 nr (U k) ≤ d)
    (hkeep : ∀ i, below i = true → V i ∈ convexHull ℝ (Set.range U))
    (hfoot : ∀ i, below i = true → V i + ((d - lin3 nr (V i)) / lin3 nr nr) • nr ∈ convexHull ℝ (Set.range U))
    (hrefl : ∀ j, below j = false → ∃ i, below i = true ∧ V j = V i + (2 * (d - lin3 nr (V i)) / lin3 nr nr) • nr) :
    convexHull ℝ (Set.range V) ∩ {z | lin3 nr z ≤ d} = convexHull ℝ (Set.range U) := by
  refine hull_cut V U nr d below hb ha hU hkeep ?_
  intro i j hi hj
  obtain ⟨k, hk, hVj⟩ := hrefl j hj
  have hli := hb i hi
  have hlk := hb k hk
  have hlj := ha j hj
  set N := lin3 nr nr with hN
  have hN0 : N ≠ 0 := by
    intro h0
    rw [hVj, map_add, map_smul, ← hN, h0, div_zero, zero_smul] at hlj
    simp only [add_zero] at hlj
    linarith
  have hlj' : lin3 nr (V j) = lin3 nr (V k) + 2 * (d - lin3 nr (V k)) := by
    rw [hVj, map_add, map_smul, ← hN, smul_eq_mul]; field_simp
  set ai := d - lin3 nr (V i) with hai
  set ak := d - lin3 nr (V k) with hak
  have hs : 0 < ai + ak := by rw [hlj'] at hlj; linarith
  have hai0 : 0 ≤ ai := by linarith
  have hak0 : 0 ≤ ak := by linarith
  set t := ai / (ai + ak) with ht
  have ht0 : 0 ≤ t := div_nonneg hai0 hs.le
  have ht1 : 0 ≤ 1 - t := by rw [ht, one_sub_div hs.ne']; exact div_nonneg (by linarith) hs.le
  have key : cutPt (lin3 nr) d (V i) (V j) =
      (1 - t) • (V i + (ai / N) • nr) + t • (V k + (ak / N) • nr) := by
    rw [cutPt, hlj', hVj]
    have e1 : (lin3 nr (V k) + 2 * ak - d) / (lin3 nr (V k) + 2 * ak - lin3 nr (V i)) = 1 - t := by
      rw [ht, one_sub_div hs.ne']; congr 1 <;> rw [hai, hak] <;> ring
    have e2 : (d - lin3 nr (V i)) / (lin3 nr (V k) + 2 * ak - lin3 nr (V i)) = t := by
      rw [ht]; congr 1; rw [hai, hak]; ring
    rw [e1, e2]
    have e3 : t * (2 * ak / N) = (1 - t) * (ai / N) + t * (ak / N) := by
      rw [ht, one_sub_div hs.ne']; field_simp; ring
    rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, e3, add_smul]
    abel
  rw [key]
  exact convex_convexHull ℝ _ (hfoot i hi) (hfoot k hk) ht1 ht0 (by ring)

end P7XMedGen

end GoldbergRevisited
