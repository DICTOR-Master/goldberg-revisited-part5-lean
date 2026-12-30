module

public import Mathlib

@[expose] public section

/-!
# Goldberg Revisited, Part V: Goldberg's space-filling enneahedra fill space (statements)

**What "fills space" means here** (as in Parts I to IV). `IsTiling P g` (for a family `g : ι → Space ≃ᵃⁱ[ℝ] Space` of
isometries of Euclidean 3-space) says: `P` is a convex body (compact, convex, with non-empty interior); the index type
is countable; the copies `g i '' P` cover space; they have pairwise disjoint interiors; and they are locally finite.
`FillsSpace P` says that some such family exists.

**The pieces.** M. Goldberg, "On the space-filling enneahedra", Geom. Dedicata 12 (1982) 297–306, the table of the known
convex space-filling enneahedra, 9-I to 9-XXX. Each piece is the convex hull of its corners, or the part of a parent solid
cut off by planes or half-planes through its centre, rebuilt from Goldberg's constructions and from the parents he defines in
his other papers (namespace `GoldbergRevisited.Enneahedra` below; the parents of Part IV are reused from the namespace
`GoldbergRevisited.Octahedra`). Stated for every parameter value in the hypotheses: 9-II and 9-II-0
(every stretch along `(1,1,1)`), 9-III, 9-X, 9-X-1 and 9-XII (every prism or cell, with one cutting plane each), and 9-XVII,
9-XVIII, 9-XXX as said below; one member elsewhere. The parents 13-III and 13-III-0 and their
thirds are given in the triangular frame `hexMap : (u, v, z) ↦ (u + v/2, √3/2 · v, z)`. The table facts are statements about
Goldberg's printed rows, given as data (`p5Table`). 9-XVII, 9-XVIII and the union behind 9-XXX are pieces of the equilateral
triangular prism; they are given as the member of height `√6/2` (circumradius 1), scaled by `√2` and placed with the axis of the
prism along `(1,1,1)`, where all corners are rational; the theorems are for the image of that member under every stretch
`Octahedra.stretch111 a`, `a > 0`, along the axis, that is for every height of the prism. For 9-XXX also every pinwheel fraction `0 < f < 1/2` (`goldberg9XXXf_fillsSpace`; `union9XXXf f` is the union of four 7-XXIX of fraction `f` in the same frame; `goldberg9XXXf_quarter`: the member `1/4` is `goldberg9XXX`; `goldberg9XXXf_control`: the member `1/3` is not); that this half has Goldberg's nine faces, 17 edges and 1044-46 for `0 < f < 1/2` is not a Lean statement. 9-XXIII to
9-XXVII are convex hulls of the exact corners of the Dirichlet region of one point of an orbit of a cubic space group, one
member each, matched to E. Koch's regions (Dissertation, Marburg 1972) by Goldberg's rows. Where a definition below says "the
Dirichlet region", it is this hull; that the hull is the region, the match with Koch's numbers, the numbers of faces and edges,
and that the rebuilt 13-I and 13-I-0 are Goldberg's, are not Lean statements. 9-XIII to 9-XVI are the halves of Goldberg's 13-I and 13-I-0 (1979), rebuilt from
interlocking layers, one member each, given in the coordinates `(x, y, z/h)` where the corners are rational; `further_fillsSpace` is for three nine-faced solids that are not in Goldberg's table. `goldberg10XXIII_fillsSpace` and `goldberg8XXXIX_fillsSpace` are for the solids rebuilt for 10-XXIII and 8-XXXIX of Goldberg's "On the space-filling decahedra" (Structural Topology 7 (1982) 39–44), two other halves of the union of four 7-XXVII behind 9-XXII, by other planes through its 2-fold axis; they are not in the Part V paper, and that they are his solids is not a Lean statement. The definitions block begins with the Parts I-II block and the namespace
`Octahedra` taken from the Part IV entry (the terms word for word; some docstrings are worded differently; `axisMap` is from an earlier commit of that entry), because the statements use `Space`, `FillsSpace` and the parents from them. The second namespace `Enneahedra` block (`union9XXXf`, `goldberg9XXXf`) is that of `GoldbergRevisited/Statement5f.lean`, word for word.
-/

namespace GoldbergRevisited

open Set

/-- Euclidean 3-space -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- `P` is a convex body: compact, convex, with non-empty interior -/
def IsConvexBody (P : Set Space) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty

/-- **the isometric copies `g i '' P` tile space**: (d) `P` is a convex body (compact, convex, non-empty
interior), the index type is countable, and the copies (a) cover space, (b) have pairwise disjoint interiors, and
(c) are locally finite: every bounded set meets only finitely many of them -/
def IsTiling {ι : Type} (P : Set Space) (g : ι → Space ≃ᵃⁱ[ℝ] Space) : Prop :=
  IsConvexBody P ∧ Countable ι ∧ (⋃ i, g i '' P) = univ ∧
    (Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))) ∧
    ∀ B : Set Space, Bornology.IsBounded B → {i | (g i '' P ∩ B).Nonempty}.Finite

/-- **`P` fills space**: some family of isometric copies of `P` (rotations, reflections, translations) is a
tiling in the sense of `IsTiling` -/
def FillsSpace (P : Set Space) : Prop :=
  ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g

/-- the translation of space by the integer vector `x` -/
noncomputable def intShift (x : Fin 3 → ℤ) : Space ≃ᵃⁱ[ℝ] Space :=
  AffineIsometryEquiv.constVAdd ℝ Space (WithLp.toLp 2 fun i => (x i : ℝ))

/-- the centre pyramid of the unit cube: the convex hull of the face `z = 0` of `[0,1]³` and the centre -/
def cubePyramid : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 1, 0], !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-II-0 (trapezoidal pyramid) with rhombus half-diagonals `p`, `q` and slope `s` -/
def goldberg5II0 (p q s : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[-p, 0, 3 * (s * p)], !₂[0, q, 2 * (s * p)]}

/-- Goldberg's 5-III (rhombic pyramid): the centre pyramid on one face of the rhombohedron with edge vectors
`(r, s, s)`, `(s, r, s)`, `(s, s, r)` -/
def goldberg5III (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r, s, s], !₂[r + s, r + s, 2 * s], !₂[s, r, s],
    !₂[(r + 2 * s) / 2, (r + 2 * s) / 2, (r + 2 * s) / 2]}

/-- the TRD trapezoid pyramid, in Euclidean coordinates -/
def trdTrapezoidPyramid : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, -(√3 / 3), -(√6 / 12)], !₂[0, -(√3 / 3), √6 / 12],
    !₂[1 / 2, -(√3 / 6), -(√6 / 6)], !₂[1 / 2, -(√3 / 6), √6 / 6]}

/-- Goldberg's 5-IV (rhombic pyramid, one third of a rhombohedron): apex the 3-fold vertex `0` of the rhombohedron
with edge vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)`, over the face at the opposite vertex spanned from `(s, s, r)` -/
def goldberg5IV (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r + 2 * s, r + 2 * s, r + 2 * s], !₂[r + s, 2 * s, r + s], !₂[s, s, r],
    !₂[2 * s, r + s, r + s]}

/-- Goldberg's 5-V (truncated prism): half of the regular sphenoid Sommerville No. 1 -/
def goldberg5V : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[1, 0, 0],
    !₂[1 / 2, 1 / 2, 1 / 2], !₂[1 / 2, -1 / 2, 1 / 2]}

/-- Goldberg's 5-VI-0 (pyramid): half of 5-V, cut by the plane `x = y` through its 2-fold axis -/
def goldberg5VI0 : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, 0, 0],
    !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-VII (truncated prism): half of 5-V, cut by its mirror plane `y = 0` -/
def goldberg5VII : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 0, 1 / 2], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[1, 0, 0],
    !₂[1 / 2, 0, 1 / 2], !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-I (triangular prism) with base `0, (b₁, 0, 0), (c₁, c₂, 0)` and lateral edge `(d₁, d₂, d₃)` -/
def goldberg5I (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[b₁, 0, 0], !₂[c₁, c₂, 0], !₂[d₁, d₂, d₃], !₂[b₁ + d₁, d₂, d₃],
    !₂[c₁ + d₁, c₂ + d₂, d₃]}

/-- Goldberg's 5-II-1 (truncated prism): half of the rhombic prism with half-diagonals `p`, `q` between the planes
`z = s x` and `z = 2 h₀ - s x` -/
def goldberg5II1 (p q s h₀ : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[-p, 0, 2 * h₀ + s * p], !₂[0, q, 2 * h₀],
    !₂[p, 0, 2 * h₀ - s * p]}

/-- Goldberg's 5-VI-1 (truncated prism): 5-V cut by the plane `x = k y` through its 2-fold axis -/
def goldberg5VI1 (k : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, 0, 0],
    !₂[k / 2, 1 / 2, 1 / 2], !₂[-(k / 2), -1 / 2, 1 / 2]}

/-- Goldberg's 5-VIII-1 (truncated prism, a quarter of a trapezoidal prism); `c = cot θ` -/
def goldberg5VIII1 (h c W : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, h, 0], !₂[h * c, 0, h], !₂[W / 2 - h * c / 2, 0, 0],
    !₂[W / 2 + h * c / 2, h, 0], !₂[W / 2 - h * c / 2, 0, h]}

/-- Goldberg's 5-VIII-0 (trapezoidal pyramid): 5-VIII-1 with `W = 3 h c` -/
def goldberg5VIII0 (h c : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, h, 0], !₂[h * c, 0, h], !₂[h * c, 0, 0], !₂[2 * (h * c), h, 0]}

/-- Goldberg's 5-IX (trapezoidal pyramid): half of the centre pyramid of a cube -/
def goldberg5IX (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 1 - a, -1], !₂[1, a - 1, -1], !₂[0, 0, 0], !₂[-1, -1, -1], !₂[1, -1, -1]}

/-- Goldberg's 5-X (trapezoidal pyramid): half of a special 5-IV -/
def goldberg5X (t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1 - t, 1 + t, 1 - t], !₂[1 + t, 1 - t, t - 1], !₂[0, 0, 0], !₂[0, 2, 0], !₂[1, 1, -1]}

/-- Goldberg's 5-XI (truncated pyramid): half of the family-1 tetrahedron -/
def goldberg5XI (a l : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[(1 - l) / 2, (1 - l) * √3 / 2, 2 * a * (1 - l)], !₂[0, 0, 3 * a / 2],
    !₂[1, 0, a], !₂[3 / 4, √3 / 4, 3 * a / 2], !₂[1 - l, 0, a + 2 * a * l]}

/-- Goldberg's 5-XII (truncated prism): the augmented family-1 tetrahedron -/
def goldberg5XII (a h : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, 3 * a + h], !₂[1, 0, a + h],
    !₂[1 / 2, √3 / 2, 2 * a + h]}

/-- Goldberg's 5-XIII-1 (truncated prism): half of 5-XII -/
def goldberg5XIII1 (a h k : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, (3 * a + h) / 2],
    !₂[1, 0, a + h - k], !₂[1 / 2, √3 / 2, 2 * a + k]}

/-- Goldberg's 5-XIII-0 (trapezoidal pyramid): 5-XIII-1 with `k = 0` -/
def goldberg5XIII0 (a h : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, (3 * a + h) / 2], !₂[1, 0, a + h]}

/-- Goldberg's 5-XIV-1 (truncated prism): three per 120-degree screw period of an equilateral prism -/
def goldberg5XIV1 (p q f : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, p], !₂[1 / 2, √3 / 2, p + q], !₂[0, 0, 2 * p + q + f],
    !₂[1, 0, 2 * p + 2 * q + f], !₂[1 / 2, √3 / 2, p + q + f]}

/-- Goldberg's 5-XIV-0 (trapezoidal pyramid): 5-XIV-1 with `f = 0` -/
def goldberg5XIV0 (p q : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, p], !₂[1 / 2, √3 / 2, p + q], !₂[0, 0, 2 * p + q], !₂[1, 0, 2 * p + 2 * q]}

/-- Goldberg's 6-I (quadrilateral prism): base `0, (b₁, 0, 0), (c₁, c₂, 0), (d₁, d₂, 0)`, lateral edge `(e₁, e₂, e₃)` -/
def goldberg6I (b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[b₁, 0, 0], !₂[c₁, c₂, 0], !₂[d₁, d₂, 0], !₂[e₁, e₂, e₃], !₂[b₁ + e₁, e₂, e₃],
    !₂[c₁ + e₁, c₂ + e₂, e₃], !₂[d₁ + e₁, d₂ + e₂, e₃]}

/-- Goldberg's 6-II-0 (truncated rhombic prism, 11 edges): rhombus half-diagonals `p`, `q`, slope `s` -/
def goldberg6II0 (p q s : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[0, -q, 0], !₂[-p, 0, 3 * (s * p)],
    !₂[0, q, 2 * (s * p)], !₂[0, -q, 2 * (s * p)]}

/-- Goldberg's 6-II-1 (truncated rhombic prism, 12 edges): rhombus half-diagonals `p`, `q`, slope `s`, height `h` -/
def goldberg6II1 (p q s h : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[0, -q, 0], !₂[-p, 0, h + s * p],
    !₂[0, q, h], !₂[p, 0, h - s * p], !₂[0, -q, h]}

/-- Goldberg's 6-III-1 (truncated prism, 12 edges): half of the isosceles trapezoidal prism with half-widths `x₀`
(at `z = 0`) and `X` (at `z = H`) and depth `2 m`, cut by the plane `x = k y` -/
def goldberg6III1 (X x₀ H m k : ℝ) : Set Space :=
  convexHull ℝ {!₂[k * m, m, 0], !₂[-(k * m), -m, 0], !₂[-(k * m), -m, H], !₂[k * m, m, H], !₂[x₀, m, 0],
    !₂[x₀, -m, 0], !₂[X, -m, H], !₂[X, m, H]}

/-- Goldberg's 6-III-0 (truncated prism, 11 edges): 6-III-1 with `k = x₀ / m`, the cutting plane through the diagonal of
the narrow face `z = 0` -/
def goldberg6III0 (X x₀ H m : ℝ) : Set Space :=
  convexHull ℝ {!₂[x₀, m, 0], !₂[-x₀, -m, 0], !₂[-x₀, -m, H], !₂[x₀, m, H], !₂[x₀, -m, 0], !₂[X, -m, H],
    !₂[X, m, H]}

/-- Goldberg's 6-IV-1 (truncated square prism, 12 edges): one twist segment -/
def goldberg6IV1 (α β t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β], !₂[1, 1, α - β + t],
    !₂[-1, 1, α + β + t], !₂[-1, -1, -α + β + t], !₂[1, -1, -α - β + t]}

/-- Goldberg's 6-IV-0 (truncated square prism, 11 edges): one twist segment with `t = 2 α` -/
def goldberg6IV0 (α β : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β], !₂[1, 1, 3 * α - β],
    !₂[-1, 1, 3 * α + β], !₂[-1, -1, α + β]}

/-- Goldberg's 6-V-1 (truncated square prism, 12 edges): two twist segments -/
def goldberg6V1 (α β t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β],
    !₂[1, 1, -α - β + 2 * t], !₂[-1, 1, α - β + 2 * t], !₂[-1, -1, α + β + 2 * t], !₂[1, -1, -α + β + 2 * t]}

/-- Goldberg's 6-V-0 (truncated square prism, 11 edges): two twist segments with `t = α + β` -/
def goldberg6V0 (α β : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β],
    !₂[-1, 1, 3 * α + β], !₂[-1, -1, 3 * α + 3 * β], !₂[1, -1, α + 3 * β]}

/-- Goldberg's 6-XVIII (truncated pentagonal prism, 12 edges, 1/2 of a prism): the prism with lateral vector
`(dx, 0, L)` over the house pentagon `(w, 0)`, `(w, b)`, `(0, b + c)`, `(-w, b)`, `(-w, 0)`, halved through its 2-fold axis (the
line `x = dx / 2`, `z = L / 2`) by the plane through the wall edge `x = -w` of the bottom pentagon and the wall edge
`x = dx + w` of the top pentagon; the part containing the bottom pentagon -/
def goldberg6XVIII (w b c L dx : ℝ) : Set Space :=
  convexHull ℝ {!₂[w, 0, 0], !₂[dx + w, 0, L], !₂[-w, 0, 0], !₂[w, b, 0], !₂[dx + w, b, L], !₂[-w, b, 0],
    !₂[0, b + c, 0], !₂[dx / 2, b + c, L / 2]}

/-- Goldberg's 6-VI (double triangular pyramid, 1/4 of a cube) -/
def goldberg6VI : Set Space :=
  convexHull ℝ {!₂[1, 1, 1], !₂[-1, 1, 1], !₂[1, -1, 1], !₂[1, 1, -1], !₂[0, 0, 0]}

/-- Goldberg's 6-VII (ungulated quadrilateral prism, 1/6 of the rhombohedron with edge vectors `(r, s, s)`,
`(s, r, s)`, `(s, s, r)`) -/
def goldberg6VII (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r, s, s], !₂[r + s / 2, r / 2 + s, 3 * s / 2],
    !₂[r / 2 + s, r + s / 2, 3 * s / 2], !₂[r + s / 2, r / 4 + 5 * s / 4, r / 4 + 5 * s / 4],
    !₂[r / 4 + 5 * s / 4, r + s / 2, r / 4 + 5 * s / 4], !₂[r / 2 + s, r / 2 + s, r / 2 + s]}

/-- Goldberg's 6-X (ungulated quadrilateral pyramid, 1/3 of a rhombohedron): the rhombohedron with edge vectors
`(r, s, s)`, `(s, r, s)`, `(s, s, r)` cut by three half-planes at 120 degrees about its 3-fold axis, the first through
the direction `d = (1, a, -1 - a)` (coefficients in the parent's edge basis `(r, s, s)`, `(s, r, s)`, `(s, s, r)`; in ambient coordinates the half-plane
runs along `(r - s) (1, a, -1 - a)`) -/
def goldberg6X (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r + s, r + s, 2 * s],
    !₂[(a * r + 2 * a * s + 2 * r + s) / (a + 2), (2 * a * r + a * s + r + 2 * s) / (a + 2), 3 * s * (a + 1) / (a + 2)],
    !₂[r + 2 * s, r + 2 * s, r + 2 * s],
    !₂[3 * s * (a + 1) / (a + 2), (a * r + 2 * a * s + 2 * r + s) / (a + 2), (2 * a * r + a * s + r + 2 * s) / (a + 2)]}

/-- Goldberg's 6-VIII (ungulated quadrilateral pyramid, 1/6 of a rhombohedron): the half of the rhombohedron with edge
vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)` at its 3-fold vertex `0` cut by three half-planes about the axis, the
first through `d = (1, a, -1 - a)` (coefficients in the parent's edge basis `(r, s, s)`, `(s, r, s)`, `(s, s, r)`; in ambient coordinates the half-plane
runs along `(r - s) (1, a, -1 - a)`) -/
def goldberg6VIII (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r / 2 + s, r + s / 2, 3 * s / 2],
    !₂[(a * r / 2 + a * s + r + s / 2) / (a + 1), (a * r + a * s / 2 + r / 2 + s) / (a + 1), 3 * s / 2],
    !₂[3 * s / 2, r + s / 2, r / 2 + s],
    !₂[3 * s / 2, (a * r / 2 + a * s + r + s / 2) / (a + 1), (a * r + a * s / 2 + r / 2 + s) / (a + 1)],
    !₂[r / 2 + s, r / 2 + s, r / 2 + s]}

/-- Goldberg's 6-IX (double triangular pyramid, 1/12 of a cube) -/
def goldberg6IX : Set Space :=
  convexHull ℝ {!₂[1, 1, 1], !₂[1, 1, -1], !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 0]}

/-- Goldberg's 6-XI (double triangular pyramid, 1/4 of the space-filling octahedron): the double pyramid over the
square `[-1, 1]²` with apexes `(0, 0, ±1)` cut by the two perpendicular planes through its axis with directions
`(1, m)` and `(-m, 1)` -/
def goldberg6XI (m : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, 0], !₂[1, m, 0], !₂[0, 0, 1], !₂[0, 0, -1], !₂[-m, 1, 0]}

/-- Goldberg's 6-XII (truncated quadrilateral pyramid, 1/24 of a truncated octahedron) -/
def goldberg6XII : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 1, 2], !₂[0, 0, 2], !₂[1, 1, 1], !₂[-1, 1, 1], !₂[1 / 2, 1 / 2, 2],
    !₂[-1 / 2, 1 / 2, 2], !₂[0, 3 / 2, 3 / 2]}

/-- Goldberg's 6-XIII (ungulated quadrilateral pyramid, 1/12 of the 16-faced space-filler) -/
def goldberg6XIII : Set Space :=
  convexHull ℝ {!₂[1 / 2, 3 / 2, -1 / 2], !₂[-1 / 2, 3 / 2, 1 / 2], !₂[1, 1, -1 / 2], !₂[-1 / 2, 1, 1],
    !₂[1 / 2, 1 / 2, 1 / 2], !₂[1, 1, -1], !₂[-1, 1, 1], !₂[0, 0, 0]}

/-- Goldberg's 6-XIV (ungulated quadrilateral pyramid, 11 edges, 1/12 of the 16-faced space-filler): the seven-faced
part over one hexagon cut by half-planes from `d = (-1, 1 + a, -a)` not cutting the small triangles (`d` in the
edge basis of the parent rhombohedron `(-1, 1, 1)`, `(1, -1, 1)`, `(1, 1, -1)`, before the swap of `y` and `z`; in the
coordinates below the first half-plane passes through the corner `(3/2, a + 1/2, -a - 1/2)`) -/
def goldberg6XIV (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[3 / 2, 1 / 2, -1 / 2], !₂[3 / 2, a + 1 / 2, -a - 1 / 2], !₂[1 / 2, 3 / 2, -1 / 2],
    !₂[-a - 1 / 2, 3 / 2, a + 1 / 2], !₂[1 / 2, 1 / 2, 1 / 2], !₂[1, 1, -1], !₂[0, 0, 0]}

/-- Goldberg's 6-XV (doubly truncated prism, 1/2 of 5-XII): 5-XII cut through its axis Y-Y by the plane meeting the
line of `CF` at height `ζ` (`A = (0, 0, 0)`, `B = (1, 0, a)`, `C = (1/2, √3/2, 2a)` the lower corners of `goldberg5XII a h`
and `D, E, F` the corners above them; Y-Y the 2-fold axis through the midpoint of `AD`; the part containing `A`, `C`, `F`); each corner `(u, v, z)` of the equilateral-prism frame is written as
`(u + v/2, √3/2 · v, z)` -/
def goldberg6XV (a h ζ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, (3 * a + h) / 2], !₂[1 / 2, √3 / 2, 2 * a], !₂[1 / 2, √3 / 2, 2 * a + h],
    !₂[(3 * a + h) / (2 * ζ - a - h) / 2, √3 / 2 * ((3 * a + h) / (2 * ζ - a - h)),
      (3 * a + h) / (2 * ζ - a - h) * (2 * ζ - 2 * a - h)],
    !₂[(3 * a + h) / (2 * ζ - a - h), 0, a * ((3 * a + h) / (2 * ζ - a - h))],
    !₂[(2 * a - ζ) / (4 * a + h - 2 * ζ) + (2 * a + h - ζ) / (4 * a + h - 2 * ζ) / 2,
      √3 / 2 * ((2 * a + h - ζ) / (4 * a + h - 2 * ζ)), a * (6 * a + 2 * h - 3 * ζ) / (4 * a + h - 2 * ζ)],
    !₂[(2 * a + h - ζ) / (4 * a + h - 2 * ζ) + (2 * a - ζ) / (4 * a + h - 2 * ζ) / 2,
      √3 / 2 * ((2 * a - ζ) / (4 * a + h - 2 * ζ)),
      (a * (3 * a + h - ζ) + (a + h) * (3 * a + h - 2 * ζ)) / (4 * a + h - 2 * ζ)]}

/-- Goldberg's 6-XVI (double triangular pyramid, the clam) -/
def goldberg6XVI : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 1, 1], !₂[0, 0, 1 / 2], !₂[0, 1 / 2, 0]}

/-- Goldberg's 6-XVII (ungulated quadrilateral pyramid, 1/2 of the clam): the clam cut through its axis by the plane
with normal `(1, t, -t)` -/
def goldberg6XVII (t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 0, 0], !₂[0, 0, 0], !₂[t / (t + 2), 0, 1 / (t + 2)], !₂[0, 1 / 2, 0],
    !₂[-t / (t + 2), 1 / (t + 2), 0], !₂[0, 1, 1]}

/-- Goldberg's 6-XIX (ungulated triangular prism, 1/2 of a prism): the prism with lateral vector `(dx, 0, L)` over the
isosceles triangle `(±w, 0)`, `(0, c)`, cut through its axis by the plane meeting the ends at `x = -e` and `x = dx + e` -/
def goldberg6XIX (w c L dx e : ℝ) : Set Space :=
  convexHull ℝ {!₂[w, 0, 0], !₂[dx + w, 0, L], !₂[-e, 0, 0], !₂[dx + e, 0, L], !₂[0, c, 0], !₂[dx / 2, c, L / 2],
    !₂[dx + e, c * (w - e) / w, L], !₂[-e, c * (w - e) / w, 0]}

/-- Goldberg's 6-XX (double triangular pyramid, 1/2 of the diamond-seven) -/
def goldberg6XX : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 0, 1], !₂[0, 1, 1], !₂[0, 1 / 2, 0]}

/-- 6-XX-0, **our reconstruction** (no construction in Goldberg's text): 6-XX scaled by `lam` along `y` (`lam = 1` is
6-XX) -/
def goldberg6XX0 (lam : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 0, 1], !₂[0, lam, 1], !₂[0, lam / 2, 0]}

/-- Goldberg's 6-XXI (1980; frustum of a rhombic pyramid): one third of the seven-cube cluster, scaled by `lam`
along `x = y = z` -/
def goldberg6XXI (lam : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[2 * lam / 3 + 4 / 3, 2 * lam / 3 - 2 / 3, 2 * lam / 3 - 2 / 3],
    !₂[4 * lam / 3 + 2 / 3, 4 * lam / 3 + 2 / 3, 4 * lam / 3 - 4 / 3],
    !₂[2 * lam / 3 - 2 / 3, 2 * lam / 3 + 4 / 3, 2 * lam / 3 - 2 / 3], !₂[lam, lam, lam],
    !₂[4 * lam / 3 + 2 / 3, 4 * lam / 3 - 1 / 3, 4 * lam / 3 - 1 / 3],
    !₂[5 * lam / 3 + 1 / 3, 5 * lam / 3 + 1 / 3, 5 * lam / 3 - 2 / 3],
    !₂[4 * lam / 3 - 1 / 3, 4 * lam / 3 + 2 / 3, 4 * lam / 3 - 1 / 3]}

namespace Octahedra

open Set

/-- Goldberg's gabled rhombohedron (one member) -/
def gable : Set Space := convexHull ℝ {!₂[0, 0, 0], !₂[0, 1, 1], !₂[(1/6), (-1/3), (1/2)], !₂[(1/6), (2/3), (3/2)], !₂[1, 0, 1], !₂[1, 1, 0], !₂[1, 1, 2], !₂[1, 2, 1], !₂[(4/3), (11/6), (1/2)], !₂[2, 1, 1], !₂[2, 2, 2], !₂[(7/3), (11/6), (3/2)]}

/-- Goldberg's fused triangular prisms (one member) -/
def fused : Set Space := convexHull ℝ {!₂[0, 0, 0], !₂[0, (1/3), (-1/2)], !₂[0, 1, 0], !₂[1, 0, (3/4)], !₂[1, 1, (3/4)], !₂[2, 0, 0], !₂[2, (1/3), (-1/2)], !₂[2, 1, 0]}

/-- Goldberg's double bee-cell (the trapezo-rhombic dodecahedron, one member) -/
def doubleBee : Set Space := convexHull ℝ {!₂[(-1), 0, 0], !₂[(-1/2), (-1/2), (-1/2)], !₂[(-1/2), (-1/2), (1/2)], !₂[(-1/2), (1/2), (-1/2)], !₂[(-1/3), (2/3), (2/3)], !₂[(-1/6), (-1/6), (5/6)], !₂[(-1/6), (5/6), (-1/6)], !₂[0, (-1), 0], !₂[0, 0, (-1)], !₂[(1/2), (-1/2), (-1/2)], !₂[(1/2), (1/2), (1/2)], !₂[(2/3), (-1/3), (2/3)], !₂[(2/3), (2/3), (-1/3)], !₂[(5/6), (-1/6), (-1/6)]}

/-- Goldberg's rectangular honeycomb cell 12-II with unequal caps (one member) -/
def cell12a : Set Space := convexHull ℝ {!₂[(-1), (-3/2), (-13/8)], !₂[(-1), (-3/2), (41/30)], !₂[(-1), 0, (-2)], !₂[(-1), 0, (5/3)], !₂[(-1), (3/2), (-13/8)], !₂[(-1), (3/2), (41/30)], !₂[0, (-3/2), (-17/8)], !₂[0, (-3/2), (17/10)], !₂[0, 0, (-5/2)], !₂[0, 0, 2], !₂[0, (3/2), (-17/8)], !₂[0, (3/2), (17/10)], !₂[1, (-3/2), (-13/8)], !₂[1, (-3/2), (41/30)], !₂[1, 0, (-2)], !₂[1, 0, (5/3)], !₂[1, (3/2), (-13/8)], !₂[1, (3/2), (41/30)]}

/-- Goldberg's trapezoidal honeycomb cell 12-V (one member) -/
def trap12V : Set Space := convexHull ℝ {!₂[(-3/2), 1, (-2)], !₂[(-3/2), 1, 2], !₂[(-1), 0, (-29/12)], !₂[(-1), 0, (29/12)], !₂[(-1/2), (-1), (-2)], !₂[(-1/2), (-1), 2], !₂[0, (-1), (-25/12)], !₂[0, (-1), (25/12)], !₂[0, (1/2), (-17/6)], !₂[0, (1/2), (17/6)], !₂[0, 1, (-11/4)], !₂[0, 1, (11/4)], !₂[(1/2), (-1), (-2)], !₂[(1/2), (-1), 2], !₂[1, 0, (-29/12)], !₂[1, 0, (29/12)], !₂[(3/2), 1, (-2)], !₂[(3/2), 1, 2]}

/-- the join of 8-XXI (one member) -/
def join21 : Set Space := convexHull ℝ {!₂[0, 0, (-1/2)], !₂[0, 0, 1], !₂[(1/4), (3/4), 0], !₂[(3/4), (-1/4), 0], !₂[(3/4), (1/4), (-1)], !₂[(3/4), (1/4), 2], !₂[1, 0, (-1/2)], !₂[1, 0, 1]}

/-- the join of 8-XXI-1 (one member) -/
def join21i : Set Space := convexHull ℝ {!₂[0, 0, (-1/2)], !₂[0, 0, (4/3)], !₂[(1/4), (3/4), 0], !₂[(1/4), (3/4), (1/3)], !₂[(3/4), (-1/4), 0], !₂[(3/4), (-1/4), (1/3)], !₂[(3/4), (1/4), (-1)], !₂[(3/4), (1/4), (7/3)], !₂[1, 0, (-1/2)], !₂[1, 0, (4/3)]}

/-- Goldberg's ten-of-diamonds -/
def tenOfDiamonds : Set Space := convexHull ℝ {!₂[1, 0, 0], !₂[(-1), 0, 0], !₂[0, (1/2), 0], !₂[0, (-1/2), 0], !₂[0, 1, 1], !₂[0, (-1), 1], !₂[(1/2), 0, 1], !₂[(-1/2), 0, 1]}

def todLow : Set Space := tenOfDiamonds ∩ {z | inner ℝ (!₂[0, 0, 1] : Space) z ≤ 1 / 2}

/-- the pencil cube -/
def pencil : Set Space := convexHull ℝ {!₂[-1, -1, -1], !₂[-1, -1, 1], !₂[-1, 1, -1], !₂[-1, 1, 1], !₂[1, -1, -1], !₂[1, -1, 1], !₂[1, 1, -1], !₂[1, 1, 1], !₂[0, 0, -2], !₂[0, 0, 2]}

def pencilHalf : Set Space := pencil ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

/-- the truncated octahedron -/
def truncOct : Set Space := convexHull ℝ {!₂[2, 1, 0], !₂[2, 0, 1], !₂[2, 0, -1], !₂[2, -1, 0], !₂[-2, 1, 0], !₂[-2, 0, 1], !₂[-2, 0, -1], !₂[-2, -1, 0], !₂[1, 2, 0], !₂[0, 2, 1], !₂[0, 2, -1], !₂[-1, 2, 0], !₂[1, -2, 0], !₂[0, -2, 1], !₂[0, -2, -1], !₂[-1, -2, 0], !₂[1, 0, 2], !₂[0, 1, 2], !₂[0, -1, 2], !₂[-1, 0, 2], !₂[1, 0, -2], !₂[0, 1, -2], !₂[0, -1, -2], !₂[-1, 0, -2]}

def p4XVIIIcone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[1, 2, -1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[-1, 1, -2] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[-2, -1, -1] : Space) z}

def p4XIXcone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[0, 1, -1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[-1, 0, -1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[-1, -1, 0] : Space) z}

def p4XXVIIcone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[-3, -1, -2] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[-2, -3, 1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[1, -2, 3] : Space) z}

def p4XXXIcone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[1, 1, -2] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[2, -1, -1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[1, 1, 1] : Space) z}

/-- Goldberg's sixteen-faced 16-I -/
def cell16 : Set Space := convexHull ℝ {!₂[(-3), (-1), 1], !₂[(-3), 1, (-1)], !₂[(-2), (-2), 2], !₂[(-2), 2, (-2)], !₂[(-1), (-3), 1], !₂[(-1), (-1), 3], !₂[(-1), 1, (-3)], !₂[(-1), 3, (-1)], !₂[1, (-3), (-1)], !₂[1, (-1), (-3)], !₂[1, 1, 3], !₂[1, 3, 1], !₂[2, (-2), (-2)], !₂[2, 2, 2], !₂[3, (-1), (-1)], !₂[3, 1, 1]}

def cell16Half : Set Space := cell16 ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

def q16cone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[0, 1, 1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[1, 0, 1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[1, 1, 0] : Space) z}

def cell16Quarter : Set Space := cell16 ∩ q16cone

def wXXXIIcone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[(-5), 3, 2] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[(-3), (-2), 5] : Space) z}

def wXXXVIcone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[(-1), 0, 1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[0, (-1), 1] : Space) z}

def capPrism1 : Set Space := convexHull ℝ {!₂[-1, -1, 0], !₂[-1, -1, 1], !₂[-1, 1, 0], !₂[-1, 1, 1], !₂[1, -1, 0], !₂[1, -1, 1], !₂[1, 1, 0], !₂[0, 0, 2], !₂[1, 1, 1]}

def capPrism2 : Set Space := convexHull ℝ {!₂[-1, -1, 0], !₂[-1, -1, 2], !₂[-1, 1, 0], !₂[-1, 1, 2], !₂[1, -1, 0], !₂[1, -1, 2], !₂[1, 1, 0], !₂[0, 0, 3], !₂[1, 1, 2]}

def capPrism4 : Set Space := convexHull ℝ {!₂[-1, -1, 0], !₂[-1, -1, 4], !₂[-1, 1, 0], !₂[-1, 1, 4], !₂[1, -1, 0], !₂[1, -1, 4], !₂[1, 1, 0], !₂[0, 0, 5], !₂[1, 1, 4]}

def bipyramid : Set Space :=
  convexHull ℝ {!₂[1, 1, 0], !₂[1, -1, 0], !₂[-1, -1, 0], !₂[-1, 1, 0], !₂[0, 0, 1], !₂[0, 0, -1]}

/-- the cell 12-II (and the rhombic dodecahedron, the square honeycomb cell): half-widths `a`, `b`, caps `u`, `w`, half-height `L` -/
def cell12 (a b u w L : ℝ) : Set Space :=
  convexHull ℝ {!₂[a, b, L], !₂[a, -b, L], !₂[-a, b, L], !₂[-a, -b, L], !₂[a, b, -L], !₂[a, -b, -L], !₂[-a, b, -L], !₂[-a, -b, -L], !₂[a, 0, L + w], !₂[-a, 0, L + w], !₂[0, b, L + u], !₂[0, -b, L + u], !₂[0, 0, L + u + w], !₂[a, 0, -(L + w)], !₂[-a, 0, -(L + w)], !₂[0, b, -(L + u)], !₂[0, -b, -(L + u)], !₂[0, 0, -(L + u + w)]}

/-- the prism over the centrally symmetric hexagon with a mirror line (Part III) -/
def hexQ (w b c L dx : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, b + c, 0], !₂[w, b, 0], !₂[w, -b, 0], !₂[0, -(b + c), 0], !₂[-w, -b, 0], !₂[-w, b, 0], !₂[dx, b + c, L], !₂[w + dx, b, L], !₂[w + dx, -b, L], !₂[dx, -(b + c), L], !₂[-w + dx, -b, L], !₂[-w + dx, b, L]}

/-- Part III's pinwheel pieces of height `H` (7-XXVII, 7-XXVIII, 7-XXIX), without the prism below (`g = 0`) -/
def pinH (f H : ℝ) : Set Space := convexHull ℝ {!₂[1 - 2 * f, 1, -H], !₂[1, 2 * f - 1, -H], !₂[0, 0, 0], !₂[1, 1, 0], !₂[1, 1 - 2 * f, H], !₂[1, 1, -H - 0], !₂[1 - 2 * f, 1, -H - 0], !₂[1, 2 * f - 1, -H - 0], !₂[0, 0, -H - 0]}

def pin6H (f H : ℝ) : Set Space := convexHull ℝ {!₂[1 - f / 2, Real.sqrt 3 * f / 2, -H], !₂[1 / 2 + f / 2, -(Real.sqrt 3 / 2) + Real.sqrt 3 * f / 2, -H], !₂[0, 0, 0], !₂[1, 0, 0], !₂[1 - f / 2, -(Real.sqrt 3 * f / 2), H], !₂[1, 0, -H - 0], !₂[1 - f / 2, Real.sqrt 3 * f / 2, -H - 0], !₂[1 / 2 + f / 2, -(Real.sqrt 3 / 2) + Real.sqrt 3 * f / 2, -H - 0], !₂[0, 0, -H - 0]}

def pin3H (f H : ℝ) : Set Space := convexHull ℝ {!₂[1 - 3 * f / 2, Real.sqrt 3 * f / 2, -H], !₂[3 * f / 2 - 1 / 2, Real.sqrt 3 * f / 2 - Real.sqrt 3 / 2, -H], !₂[0, 0, 0], !₂[1, 0, 0], !₂[1 - 3 * f / 2, -(Real.sqrt 3 * f / 2), H], !₂[1, 0, -H - 0], !₂[1 - 3 * f / 2, Real.sqrt 3 * f / 2, -H - 0], !₂[3 * f / 2 - 1 / 2, Real.sqrt 3 * f / 2 - Real.sqrt 3 / 2, -H - 0], !₂[0, 0, -H - 0]}

def zslab (h : ℝ) : Set Space := {z | -h ≤ z 2 ∧ z 2 ≤ h}

/-- the regular hexagonal prism of inradius `1/2` and height `2h` (two corners on the y-axis and the midpoints of two sides on the x-axis, as in 8-XXVII-0) -/
def hexT (h : ℝ) : Set Space :=
  (fun z : Space => !₂[-(Real.sqrt 3 / 3) * z 1, Real.sqrt 3 / 3 * z 0, z 2]) ''
    ({z | 0 * z 0 + 1 * z 1 + 0 * z 2 ≤ Real.sqrt 3 / 2} ∩ {z | 0 * z 0 + -1 * z 1 + 0 * z 2 ≤ Real.sqrt 3 / 2} ∩
      {z | Real.sqrt 3 * z 0 + 1 * z 1 + 0 * z 2 ≤ Real.sqrt 3} ∩ {z | -Real.sqrt 3 * z 0 + -1 * z 1 + 0 * z 2 ≤ Real.sqrt 3} ∩
      {z | -Real.sqrt 3 * z 0 + 1 * z 1 + 0 * z 2 ≤ Real.sqrt 3} ∩ {z | Real.sqrt 3 * z 0 + -1 * z 1 + 0 * z 2 ≤ Real.sqrt 3} ∩
      {z | 0 * z 0 + 0 * z 1 + 1 * z 2 ≤ h} ∩ {z | 0 * z 0 + 0 * z 1 + -1 * z 2 ≤ h})

/-- Part III's prism over the type-2 pentagon `(0, 3/8), (-1/4, 5/8), (-9/8, 1/2), (-1, -3/8), (-1/8, -1/2)` of height `H` -/
def pent7II (H : ℝ) : Set Space :=
  convexHull ℝ ((fun p : ℝ × ℝ => !₂[p.1, p.2, 0]) '' {(0, 3 / 8), (-1 / 4, 5 / 8), (-1 / 4 - 1 / 2 * (2 + -1 / 4), 5 / 8 + 1 / 2 * (3 / 8 - 5 / 8)), (-1, -(3 / 8)), (-1 / 4 - 1 / 2 * (2 + -1 / 4) + 1, -(5 / 8 + 1 / 2 * (3 / 8 - 5 / 8)))} ∪
    (fun p : ℝ × ℝ => !₂[p.1, p.2, H]) '' {(0, 3 / 8), (-1 / 4, 5 / 8), (-1 / 4 - 1 / 2 * (2 + -1 / 4), 5 / 8 + 1 / 2 * (3 / 8 - 5 / 8)), (-1, -(3 / 8)), (-1 / 4 - 1 / 2 * (2 + -1 / 4) + 1, -(5 / 8 + 1 / 2 * (3 / 8 - 5 / 8)))})

/-- the stretch by `lam` along `x = y = z` -/
noncomputable def stretch111 (lam : ℝ) : Space → Space :=
  fun z => !₂[(2 + lam) / 3 * z 0 + (lam - 1) / 3 * (z 1 + z 2), (2 + lam) / 3 * z 1 + (lam - 1) / 3 * (z 0 + z 2),
    (2 + lam) / 3 * z 2 + (lam - 1) / 3 * (z 0 + z 1)]

/-- the triangular frame `(u, v, z) ↦ (u + v/2, √3/2 · v, z)` -/
noncomputable def hexMap : Space → Space := fun z => !₂[z 0 + z 1 / 2, Real.sqrt 3 / 2 * z 1, z 2]

/-- Goldberg's thirteen-faced 13-III in the triangular frame (one member) -/
def cell13 : Set Space := convexHull ℝ {!₂[(-1), 1, (1/2)], !₂[(-1), 1, (3/2)], !₂[(-2/3), (1/3), 0], !₂[(-2/3), (1/3), 2], !₂[(-1/3), (-1/3), 0], !₂[(-1/3), (-1/3), 2], !₂[(-1/3), (2/3), 0], !₂[(-1/3), (2/3), 2], !₂[0, (-1), (1/2)], !₂[0, (-1), (3/2)], !₂[0, 0, (5/2)], !₂[(1/3), (-2/3), 0], !₂[(1/3), (-2/3), 2], !₂[(1/3), (1/3), 0], !₂[(1/3), (1/3), 2], !₂[(2/3), (-1/3), 0], !₂[(2/3), (-1/3), 2], !₂[1, 0, (1/2)], !₂[1, 0, (3/2)]}

def t13cone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[(-2), (-1), 0] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[(-1), 1, 0] : Space) z}

def p8IPrism : Set Space := convexHull ℝ {!₂[(-1), 1, (-1)], !₂[(-1), 1, 1], !₂[0, 0, (-1)], !₂[0, 0, 1], !₂[1, 3, (-1)], !₂[1, 3, 1], !₂[2, 0, (-1)], !₂[2, 0, 1], !₂[3, 3, (-1)], !₂[3, 3, 1], !₂[4, 1, (-1)], !₂[4, 1, 1]}

def p8IIPrism : Set Space := convexHull ℝ {!₂[0, 0, (-1)], !₂[0, 0, 1], !₂[1, 0, (-1)], !₂[1, 0, 1], !₂[1, 3, (-1)], !₂[1, 3, 1], !₂[2, 1, (-1)], !₂[2, 1, 1], !₂[3, 3, (-1)], !₂[3, 3, 1], !₂[3, 4, (-1)], !₂[3, 4, 1]}

def p8IIsPrism : Set Space := convexHull ℝ {!₂[(-39/50), (24/25), (-1)], !₂[(-39/50), (24/25), 1], !₂[(-1/2), 0, (-1)], !₂[(-1/2), 0, 1], !₂[(-9/50), (44/25), (-1)], !₂[(-9/50), (44/25), 1], !₂[(9/50), (44/25), (-1)], !₂[(9/50), (44/25), 1], !₂[(1/2), 0, (-1)], !₂[(1/2), 0, 1], !₂[(39/50), (24/25), (-1)], !₂[(39/50), (24/25), 1]}

def p8IIIPrism : Set Space := convexHull ℝ {!₂[(-1), (3/2), (-1)], !₂[(-1), (3/2), 1], !₂[0, 0, (-1)], !₂[0, 0, 1], !₂[0, 2, (-1)], !₂[0, 2, 1], !₂[(3/2), (-1/2), (-1)], !₂[(3/2), (-1/2), 1], !₂[(3/2), 1, (-1)], !₂[(3/2), 1, 1], !₂[2, 0, (-1)], !₂[2, 0, 1]}

/-- `diag(a, a, c)` -/
def diagMap (a c : ℝ) : Space → Space := fun z => !₂[a * z 0, a * z 1, c * z 2]

/-- `x ↦ a x` times the map `[[p, q], [r, s]]` of the `(y, z)`-plane -/
def yzMap (a p q r s : ℝ) : Space → Space := fun z => !₂[a * z 0, p * z 1 + q * z 2, r * z 1 + s * z 2]

/-- `s I + k u uᵀ`, `u = (1, 1, -1)` -/
def axisMap (s k : ℝ) : Space → Space := fun z =>
  !₂[(s + k) * z 0 + k * z 1 - k * z 2, k * z 0 + (s + k) * z 1 - k * z 2, -k * z 0 - k * z 1 + (s + k) * z 2]

/-- the mirror `x ↔ y` -/
def swapXY : Space → Space := fun z => !₂[z 1, z 0, z 2]

/-- **8-I (one member): the right prism over a hexagon of the first family, not centrally symmetric** -/
def goldberg8I : Set Space :=
  p8IPrism

/-- **8-II (one member): the right prism over a hexagon of the second family only** -/
def goldberg8II : Set Space :=
  p8IIPrism

/-- **8-III (one member): the right prism over a symmetric hexagon of the third family** -/
def goldberg8III : Set Space :=
  hexMap '' p8IIIPrism

/-- **8-II-s and 8-II-s-0: halves of a symmetric member of 8-II by planes through its 2-fold axis** -/
def goldberg8IIs (t r : ℝ) : Set Space :=
  p8IIsPrism ∩ {z | inner ℝ (!₂[(-44/25) * t, 0 * t, r] : Space) z ≤ 0 * t}

/-- **8-III-s and 8-III-s-0: halves of 8-III by planes through its 2-fold axis** -/
def goldberg8IIIs (t r : ℝ) : Set Space :=
  hexMap '' (p8IIIPrism ∩ {z | inner ℝ (!₂[(3/2) * t, 3 * t, r] : Space) z ≤ 3 * t})

/-- **8-IV: central halves of the prism over a centrally symmetric hexagon with a mirror line** -/
def goldberg8IV (w b c L dx n₀ n₁ n₂ d : ℝ) : Set Space :=
  hexQ w b c L dx ∩ {z | inner ℝ (!₂[n₀, n₁, n₂] : Space) z ≤ d}

/-- **8-V: the square bipyramid stretched along `(1,1,1)`** -/
def goldberg8V (lam : ℝ) : Set Space :=
  stretch111 lam '' bipyramid

/-- **8-XXIX: central halves of 8-V** -/
def goldberg8XXIX (lam : ℝ) (n : Space) : Set Space :=
  goldberg8V lam ∩ {z | inner ℝ n z ≤ 0}

/-- **8-VI: the gabled rhombohedron** -/
def goldberg8VI : Set Space :=
  gable

/-- **8-VI-0: the fused prisms** -/
def goldberg8VI0 : Set Space :=
  fused

/-- **8-VII-1: halves of the capped cube through its axis** -/
def goldberg8VII1 (a b : ℝ) : Set Space :=
  capPrism2 ∩ {z | inner ℝ (!₂[a, b, 0] : Space) z ≤ 0}

/-- **8-VII-2: halves of the capped double cube** -/
def goldberg8VII2 (a b : ℝ) : Set Space :=
  capPrism4 ∩ {z | inner ℝ (!₂[a, b, 0] : Space) z ≤ 0}

/-- **8-VII-3: halves of the capped half-cube** -/
def goldberg8VII3 (a b : ℝ) : Set Space :=
  capPrism1 ∩ {z | inner ℝ (!₂[a, b, 0] : Space) z ≤ 0}

/-- **8-VIII: half of the double bee-cell by its mirror** -/
def goldberg8VIII : Set Space :=
  doubleBee ∩ {z | inner ℝ (!₂[1, -1, 0] : Space) z ≤ 0}

/-- **8-IX: half of 12-II through four edges** -/
def goldberg8IX (a b u w L : ℝ) : Set Space :=
  cell12 a b u w L ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

/-- **8-IX from 12-II with unequal caps** -/
def goldberg8IXa : Set Space :=
  cell12a ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

/-- **8-X: a quarter of the ten-of-diamonds** -/
def goldberg8X : Set Space :=
  todLow ∩ {z | inner ℝ (!₂[1, 1 / 2, 0] : Space) z ≤ 0}

/-- **8-XI: a quarter of the ten-of-diamonds** -/
def goldberg8XI : Set Space :=
  todLow ∩ {z | inner ℝ (!₂[1, -1, 0] : Space) z ≤ 0}

/-- **8-XII: a quarter of the pencil cube** -/
def goldberg8XII : Set Space :=
  pencilHalf ∩ {z | inner ℝ (!₂[0, 1, 0] : Space) z ≤ 0}

/-- **8-XIII: a quarter of the rhombic dodecahedron** -/
def goldberg8XIII : Set Space :=
  cell12 (Real.sqrt 2) (Real.sqrt 2) 1 1 0 ∩ {z | inner ℝ (!₂[0, 0, -1] : Space) z ≤ 0} ∩ {z | inner ℝ (!₂[2, -1, 0] : Space) z ≤ 0}

/-- **13-III (one member)** -/
def goldberg13III : Set Space :=
  hexMap '' cell13

/-- **8-XIV: a third of 13-III** -/
def goldberg8XIV : Set Space :=
  hexMap '' (cell13 ∩ t13cone)

/-- **8-XV: a quarter of the square honeycomb cell** -/
def goldberg8XV : Set Space :=
  (cell12 1 1 (1 / 2) (1 / 2) (1 / 2) ∩ {z | inner ℝ (!₂[-1, -1, 2] : Space) z ≤ 0}) ∩ {z | inner ℝ (!₂[1, -1, 0] : Space) z ≤ 0}

/-- **8-XVI** -/
def goldberg8XVI : Set Space :=
  (cell12 1 1 (1 / 2) (1 / 2) (1 / 2) ∩ {z | inner ℝ (!₂[1, 1, 1] : Space) z ≤ 0}) ∩ {z | inner ℝ (!₂[1, -1, 0] : Space) z ≤ 0}

/-- **8-XVII** -/
def goldberg8XVII : Set Space :=
  (cell12 1 1 (1 / 2) (1 / 2) (1 / 2) ∩ {z | inner ℝ (!₂[3, 0, -4] : Space) z ≤ 0}) ∩ {z | inner ℝ (!₂[0, 1, 0] : Space) z ≤ 0}

/-- **8-XVIII: a sixth of the truncated octahedron** -/
def goldberg8XVIII : Set Space :=
  truncOct ∩ p4XVIIIcone

/-- **8-XIX** -/
def goldberg8XIX : Set Space :=
  truncOct ∩ p4XIXcone

/-- **8-XX: half of 12-V by its mirror** -/
def goldberg8XX : Set Space :=
  trap12V ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

/-- **8-XXI (one member)** -/
def goldberg8XXI : Set Space :=
  join21

/-- **8-XXI-1 (one member)** -/
def goldberg8XXI1 : Set Space :=
  join21i

/-- **8-XXIV: slices of 7-XXVII** -/
def goldberg8XXIV (f H h : ℝ) : Set Space :=
  pinH f H ∩ zslab h

/-- **8-XXV: slices of 7-XXVIII** -/
def goldberg8XXV (f H h : ℝ) : Set Space :=
  pin6H f H ∩ zslab h

/-- **8-XXVI: slices of 7-XXIX** -/
def goldberg8XXVI (f H h : ℝ) : Set Space :=
  pin3H f H ∩ zslab h

/-- **8-XXVII** -/
def goldberg8XXVII : Set Space :=
  truncOct ∩ p4XXVIIcone

/-- **8-XXVII-0: hexagonal cuts of 7-XXIX** -/
def goldberg8XXVII0 (f H h : ℝ) : Set Space :=
  pin3H f H ∩ hexT h

/-- **8-XXVIII: halves of the symmetric pentagonal prism through its 2-fold axis** -/
def goldberg8XXVIII (H k : ℝ) : Set Space :=
  pent7II H ∩ {z | inner ℝ (!₂[k, -k, 1] : Space) z ≤ H / 2 - 5 / 8 * k}

/-- **8-XXXI** -/
def goldberg8XXXI : Set Space :=
  truncOct ∩ p4XXXIcone

/-- **8-XXXII: a third of the nine-faced quarter of 16-I** -/
def goldberg8XXXII : Set Space :=
  cell16Quarter ∩ wXXXIIcone

/-- **8-XXXIII: a quarter of 16-I** -/
def goldberg8XXXIII : Set Space :=
  cell16Half ∩ {z | inner ℝ (!₂[0, 1, -1] : Space) z ≤ 0}

/-- **8-XXXIV: a quarter of 16-I** -/
def goldberg8XXXIV : Set Space :=
  cell16Half ∩ {z | inner ℝ (!₂[0, 1, 0] : Space) z ≤ 0}

/-- **8-XXXV: half of the pencil cube** -/
def goldberg8XXXV : Set Space :=
  pencil ∩ {z | inner ℝ (!₂[0, 1, -1] : Space) z ≤ 0}

/-- **7-XXXVI: a third of the nine-faced quarter of 16-I** -/
def goldberg7XXXVI : Set Space :=
  cell16Quarter ∩ wXXXVIcone

end Octahedra

namespace Enneahedra

open Set

/-- **9-I-1: the arm of the cluster of seven cubes** (Part III's `capPrism2`) -/
def goldberg9I1 : Set Space :=
  Octahedra.capPrism2

/-- **9-I-2: the arm of the thirteen-cube cluster** (Part III's `capPrism4`) -/
def goldberg9I2 : Set Space :=
  Octahedra.capPrism4

/-- **9-I-3: the arm of the cube with half a cube on each face** (Part III's `capPrism1`) -/
def goldberg9I3 : Set Space :=
  Octahedra.capPrism1

/-- **9-II: half of the pencil cube**, stretched by `lam` along `(1,1,1)`, by the plane `z = 0` -/
def goldberg9II (lam : ℝ) : Set Space :=
  Octahedra.stretch111 lam '' Octahedra.pencil ∩ {z | inner ℝ (!₂[0, 0, -1] : Space) z ≤ 0}

/-- **9-II-0: half of the pencil cube**, stretched by `lam` along `(1,1,1)`, by the plane `x + y = 2z` -/
def goldberg9II0 (lam : ℝ) : Set Space :=
  Octahedra.stretch111 lam '' Octahedra.pencil ∩ {z | inner ℝ (!₂[1, 1, -2] : Space) z ≤ 0}

/-- **9-III: half of the symmetric hexagonal prism** by the plane `3y - 2z = -L` through its centre -/
def goldberg9III (w b c L dx : ℝ) : Set Space :=
  Octahedra.goldberg8IV w b c L dx 0 3 (-2) (-L)

/-- **9-IV: a quarter of the truncated octahedron** (`y ≤ z`, `y + z ≤ 0`) -/
def goldberg9IV : Set Space :=
  Octahedra.truncOct ∩ {z | inner ℝ (!₂[0, 1, -1] : Space) z ≤ 0} ∩ {z | inner ℝ (!₂[0, 1, 1] : Space) z ≤ 0}

/-- **9-V: a quarter of the truncated octahedron** (`z ≥ 0`, `x ≤ 3y`) -/
def goldberg9V : Set Space :=
  Octahedra.truncOct ∩ {z | inner ℝ (!₂[0, 0, -1] : Space) z ≤ 0} ∩ {z | inner ℝ (!₂[1, -3, 0] : Space) z ≤ 0}

/-- **9-VI: a quarter of 16-I** (Part IV's nine-faced quarter) -/
def goldberg9VI : Set Space :=
  Octahedra.cell16Quarter

/-- **9-VII: half of the ten-of-diamonds** by the plane `x = 3y` through its axis -/
def goldberg9VII : Set Space :=
  Octahedra.tenOfDiamonds ∩ {z | inner ℝ (!₂[1, -3, 0] : Space) z ≤ 0}

/-- the 120-degree wedge about `(1,1,1)` between the half-planes towards `(2,-1,-1)` and `(-1,-1,2)` -/
def p5w8cone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[0, (-1), 1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[1, (-1), 0] : Space) z}

/-- **9-VIII: a third of 16-I** -/
def goldberg9VIII : Set Space :=
  Octahedra.cell16 ∩ p5w8cone

/-- the 120-degree wedge about the 3-fold axis of 13-III in the frame (half-planes at 60 and 180 degrees) -/
def p9ixcone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[(-1), 0, 0] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[0, 1, 0] : Space) z}

/-- **9-IX: a third of 13-III**, cut in the frame -/
def goldberg9IX : Set Space :=
  Octahedra.hexMap '' (Octahedra.cell13 ∩ p9ixcone)

/-- 13-III-0 in the triangular frame (layer height 1, one member) -/
def cell13z : Set Space := convexHull ℝ {!₂[(-1), 1, (1/2)], !₂[(-2/3), (1/3), 0], !₂[(-2/3), (1/3), 1], !₂[(-1/3), (-1/3), 0], !₂[(-1/3), (-1/3), 1], !₂[(-1/3), (2/3), 0], !₂[(-1/3), (2/3), 1], !₂[0, (-1), (1/2)], !₂[0, 0, (3/2)], !₂[(1/3), (-2/3), 0], !₂[(1/3), (-2/3), 1], !₂[(1/3), (1/3), 0], !₂[(1/3), (1/3), 1], !₂[(2/3), (-1/3), 0], !₂[(2/3), (-1/3), 1], !₂[1, 0, (1/2)]}

/-- **9-IX-0: a third of 13-III-0**, cut in the frame -/
def goldberg9IX0 : Set Space :=
  Octahedra.hexMap '' (cell13z ∩ p9ixcone)

/-- **9-X (`L > 0`) and 9-X-2 (`L = 0`): half of 12-II, 12-II-0** by the plane `z = 0` -/
def goldberg9X (a b u w L : ℝ) : Set Space :=
  Octahedra.cell12 a b u w L ∩ {z | inner ℝ (!₂[0, 0, -1] : Space) z ≤ 0}

/-- **9-X-1: half of 12-II** by the plane `2y = 3z` through its axis `x` -/
def goldberg9X1 (a b u w L : ℝ) : Set Space :=
  Octahedra.cell12 a b u w L ∩ {z | inner ℝ (!₂[0, 2, -3] : Space) z ≤ 0}

/-- the trapezoidal honeycomb cell 12-V-0 (one member) -/
def trap12V0 : Set Space := convexHull ℝ {!₂[(-3/2), 1, 0], !₂[(-1), 0, (-5/12)], !₂[(-1), 0, (5/12)], !₂[(-1/2), (-1), 0], !₂[0, (-1), (-1/12)], !₂[0, (-1), (1/12)], !₂[0, (1/2), (-5/6)], !₂[0, (1/2), (5/6)], !₂[0, 1, (-3/4)], !₂[0, 1, (3/4)], !₂[(1/2), (-1), 0], !₂[1, 0, (-5/12)], !₂[1, 0, (5/12)], !₂[(3/2), 1, 0]}

/-- **9-XI-0: half of 12-V-0** by the plane `z = 0` -/
def goldberg9XI0 : Set Space :=
  trap12V0 ∩ {z | inner ℝ (!₂[0, 0, 1] : Space) z ≤ 0}

/-- **9-XI-1: half of 12-V** by the plane `z = 0` -/
def goldberg9XI1 : Set Space :=
  Octahedra.trap12V ∩ {z | inner ℝ (!₂[0, 0, 1] : Space) z ≤ 0}

/-- **9-XI-2: half of 12-V** by the plane `4x = 3z` through its 2-fold axis `y` -/
def goldberg9XI2 : Set Space :=
  Octahedra.trap12V ∩ {z | inner ℝ (!₂[4, 0, -3] : Space) z ≤ 0}

/-- the planar map `(x, y, z) ↦ (p x - p y, q x + q y, z)` (square to rhombus) -/
def planarMap (p q : ℝ) : Space → Space := fun z => !₂[p * z 0 + -p * z 1, q * z 0 + q * z 1, z 2]

/-- **9-XII (`L > 0`) and 9-XII-0 (`L = 0`): half of the rhombic honeycomb cell 12-III, 12-III-0** by the plane `y = 0` through
its axis and two opposite corners of the rhombus -/
def goldberg9XII (u L p q : ℝ) : Set Space :=
  planarMap p q '' Octahedra.cell12 1 1 u u L ∩ {z | inner ℝ (!₂[0, 1, 0] : Space) z ≤ 0}

/-- **9-XVII: two 8-XXVII fused at their bases** (one member, equal heights: Part III's 7-XXIX with `f = 1/4` cut by the regular
hexagonal prism, joined with its mirror image in its base; height `√6/2`, scaled by `√2`, prism axis along `(1,1,1)`) -/
def goldberg9XVII : Set Space := convexHull ℝ {!₂[(-12/5), (-17/5), (-13/5)], !₂[(-7/3), (-10/3), (-7/3)], !₂[(-2), (-2), (-2)], !₂[(-5/3), (-5/3), (-2/3)], !₂[(-8/5), (-7/5), (-3/5)], !₂[(-6/5), (-1), (-1/5)], !₂[(-1), (-1), 0], !₂[(-3/5), (-8/5), (-7/5)], !₂[(-1/5), (-6/5), (-1)], !₂[0, 0, 0], !₂[1, 0, 1], !₂[(6/5), (1/5), 1]}

/-- **9-XVIII: two 8-XXVII-0 fused at their bases** (one member, equal heights: 8-XXVII without its bottom prism, joined with its
mirror image in its base; scaled by `√2`, prism axis along `(1,1,1)`) -/
def goldberg9XVIII : Set Space := convexHull ℝ {!₂[(-2), (-3), (-11/5)], !₂[(-29/15), (-44/15), (-29/15)], !₂[(-8/5), (-8/5), (-8/5)], !₂[(-19/15), (-19/15), (-4/15)], !₂[(-6/5), (-1), (-1/5)], !₂[(-1), (-1), 0], !₂[(-1/5), (-6/5), (-1)], !₂[0, 0, 0], !₂[1, 0, 1], !₂[(6/5), (1/5), 1]}

/-- the 120-degree wedge about `(1,1,1)` between the half-planes towards `(1,0,-1)` and `(0,-1,1)` -/
def p19cone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[1, (-2), 1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[2, (-1), (-1)] : Space) z}

/-- **9-XIX: a sixth of the truncated octahedron**, the half of its ten-faced third by the plane `x + y = z` -/
def goldberg9XIX : Set Space :=
  Octahedra.truncOct ∩ p19cone ∩ {z | inner ℝ (!₂[1, 1, -1] : Space) z ≤ 0}

/-- **9-XX: half of the eleven-faced half of 16-I** by the plane `y = -3z` -/
def goldberg9XX : Set Space :=
  Octahedra.cell16Half ∩ {z | inner ℝ (!₂[0, 1, 3] : Space) z ≤ 0}

/-- **9-XXI: Part III's pinwheel eighth 7-XXVII joined with its mirror image** (one member) -/
def goldberg9XXI : Set Space := convexHull ℝ {!₂[0, 0, (-1)], !₂[0, 0, 0], !₂[(1/2), 1, (-1)], !₂[1, (-1/2), (-1)], !₂[1, (1/2), 1], !₂[1, 1, 0], !₂[(3/2), 1, (-1)], !₂[2, 0, (-1)], !₂[2, 0, 0]}

/-- **9-XXI-1: Part III's pinwheel eighth 7-XXVII-1 joined with its mirror image** (one member) -/
def goldberg9XXI1 : Set Space := convexHull ℝ {!₂[0, 0, (-3/2)], !₂[0, 0, 0], !₂[(1/2), 1, (-3/2)], !₂[(1/2), 1, (-1)], !₂[1, (-1/2), (-3/2)], !₂[1, (-1/2), (-1)], !₂[1, (1/2), 1], !₂[1, 1, 0], !₂[(3/2), 1, (-3/2)], !₂[(3/2), 1, (-1)], !₂[2, 0, (-3/2)], !₂[2, 0, 0]}

/-- the union of four eighths `pin (1/4) 0` (two of each hand: the eighth, its mirror image in `x = 1`, the mirror images of both in
the base plane `z = -1`; eleven faces, 74-74) -/
def union9XXII : Set Space := convexHull ℝ {!₂[0, 0, (-2)], !₂[0, 0, 0], !₂[(1/2), 1, (-1)], !₂[1, (-1/2), (-1)], !₂[1, (1/2), (-3)], !₂[1, (1/2), 1], !₂[1, 1, (-2)], !₂[1, 1, 0], !₂[(3/2), 1, (-1)], !₂[2, 0, (-2)], !₂[2, 0, 0]}

/-- **9-XXII: half of the eleven-faced union of four 7-XXVII** by the plane `2x - z = 3` through its 2-fold axis -/
def goldberg9XXII : Set Space :=
  union9XXII ∩ {z | inner ℝ (!₂[2, 0, -1] : Space) z ≤ 3}

/-- **10-XXIII: half of the eleven-faced union of four 7-XXVII** by the plane `x - 2z = 3` through its 2-fold axis (ten faces; not an enneahedron) -/
def goldberg10XXIII : Set Space := union9XXII ∩ {z | inner ℝ (!₂[1, 0, -2] : Space) z ≤ 3}

/-- **8-XXXIX: half of the eleven-faced union of four 7-XXVII** by the plane `x - z = 2` through its 2-fold axis (eight faces; not an enneahedron) -/
def goldberg8XXXIX : Set Space := union9XXII ∩ {z | inner ℝ (!₂[1, 0, -1] : Space) z ≤ 2}

/-- the union of four eighths `pin (1/4) (1/2)` (two of each hand; eleven faces, 10(10)0-4(10)) -/
def union9XXII1 : Set Space := convexHull ℝ {!₂[0, 0, (-3)], !₂[0, 0, 0], !₂[(1/2), 1, (-2)], !₂[(1/2), 1, (-1)], !₂[1, (-1/2), (-2)], !₂[1, (-1/2), (-1)], !₂[1, (1/2), (-4)], !₂[1, (1/2), 1], !₂[1, 1, (-3)], !₂[1, 1, 0], !₂[(3/2), 1, (-2)], !₂[(3/2), 1, (-1)], !₂[2, 0, (-3)], !₂[2, 0, 0]}

/-- **9-XXII-1: half of the eleven-faced union of four 7-XXVII-1** by the plane `x/2 - 3z = 5` through its 2-fold axis -/
def goldberg9XXII1 : Set Space :=
  union9XXII1 ∩ {z | inner ℝ (!₂[1/2, 0, -3] : Space) z ≤ 5}

/-- the union of four sixths `pin3 (1/4) 0` of the equilateral triangular prism (7-XXIX, two of each hand: the sixth, its mirror
image in a side, the mirror images of both in the base plane; twelve faces, 66-92; height `√6/2`, scaled by `√2`, prism axis along
`(1,1,1)`) -/
def union9XXX : Set Space := convexHull ℝ {!₂[(-5/2), (-15/4), (-11/4)], !₂[(-2), (-3), (-1)], !₂[(-2), (-2), (-2)], !₂[(-3/2), (-5/4), (-1/4)], !₂[(-1), (-3), (-2)], !₂[(-1/4), (-9/4), (-1/2)], !₂[(-1/4), (-3/2), (-5/4)], !₂[0, (-1), 1], !₂[0, 0, 0], !₂[1, (-1), 0], !₂[(3/2), (1/4), (5/4)]}

/-- **9-XXX: half of the twelve-faced union of four 7-XXIX** by the plane `-x - 4y + 2z = 6` through its 2-fold axis -/
def goldberg9XXX : Set Space :=
  union9XXX ∩ {z | inner ℝ (!₂[-1, -4, 2] : Space) z ≤ 6}

/-- **9-XXIII** (Koch 9/10-1): the Dirichlet region of the point `(0, 0, 1/4)` in its orbit under the cubic space group I4_132 (no. 214; cell edge 1) -/
def goldberg9XXIII : Set Space := convexHull ℝ {!₂[(-3/8), (-1/8), (1/8)], !₂[(-3/8), (1/8), (3/8)], !₂[(-1/8), (-1/8), (-1/8)], !₂[(-1/8), (-1/8), (3/8)], !₂[(-1/8), (1/8), (1/8)], !₂[(-1/8), (1/8), (5/8)], !₂[(1/8), (-1/8), (1/8)], !₂[(1/8), (-1/8), (3/8)], !₂[(1/8), (1/8), (1/8)], !₂[(1/8), (1/8), (3/8)]}

/-- **9-XXIV** (Koch 9/8-1): the Dirichlet region of the point `(1/12, 1/4, 5/12)` in its orbit under I432 (no. 211) -/
def goldberg9XXIV : Set Space := convexHull ℝ {!₂[(-1/8), (1/4), (3/8)], !₂[0, 0, 0], !₂[0, 0, (1/2)], !₂[0, (1/2), (1/2)], !₂[(1/8), (1/4), (5/8)], !₂[(1/8), (3/8), (1/4)], !₂[(1/4), (1/8), (3/8)], !₂[(1/2), (1/2), (1/2)]}

/-- **9-XXV** (Koch 9/8-2): the Dirichlet region of the point `(1/12, 1/6, 1/4)` in its orbit under Fm-3c (no. 226, origin at a point 432) -/
def goldberg9XXV : Set Space := convexHull ℝ {!₂[(-1/20), (3/20), (1/4)], !₂[0, 0, 0], !₂[0, 0, (1/2)], !₂[0, (1/4), (1/4)], !₂[(1/20), (1/4), (3/20)], !₂[(1/20), (1/4), (7/20)], !₂[(3/20), (1/20), (1/4)], !₂[(1/4), (1/4), (1/4)]}

/-- **9-XXVI** (Koch 9/10-2): the Dirichlet region of the point `(1/12, 1/3, 1/3)` in its orbit under I-43m (no. 217) -/
def goldberg9XXVI : Set Space := convexHull ℝ {!₂[(-1/7), (3/7), (3/7)], !₂[0, 0, 0], !₂[0, (1/4), (1/2)], !₂[0, (1/2), (1/4)], !₂[0, (1/2), (1/2)], !₂[(1/14), (1/14), (5/14)], !₂[(1/14), (5/14), (1/14)], !₂[(1/7), (3/7), (4/7)], !₂[(1/7), (4/7), (3/7)], !₂[(1/2), (1/2), (1/2)]}

/-- **9-XXVII** (Koch 9/12-2): the Dirichlet region of the point `(1/12, 1/12, 1/4)` in its orbit under I-43m (no. 217) -/
def goldberg9XXVII : Set Space := convexHull ℝ {!₂[(-1/5), (1/5), (1/5)], !₂[(-3/22), (3/22), (5/11)], !₂[0, 0, 0], !₂[0, 0, (1/2)], !₂[0, (1/4), (1/2)], !₂[(1/22), (4/11), (4/11)], !₂[(3/22), (-3/22), (5/11)], !₂[(3/22), (3/22), (6/11)], !₂[(1/5), (-1/5), (1/5)], !₂[(1/4), 0, (1/2)], !₂[(3/10), (3/10), (3/10)], !₂[(4/11), (1/22), (4/11)]}

/-- **9-XXVIII**: the half of 9-XXIII by the plane `y = 0` through its 2-fold axis -/
def goldberg9XXVIII : Set Space := goldberg9XXIII ∩ {z | inner ℝ (!₂[0, 1, 0] : Space) z ≤ 0}

/-- **9-XXIX**: the half of 9-XXIV by the plane `2x + y + 2z = 5/4` through its 2-fold axis -/
def goldberg9XXIX : Set Space := goldberg9XXIV ∩ {z | inner ℝ (!₂[2, 1, 2] : Space) z ≤ (5/4)}

/-- **13-I** (Goldberg 1979, Fig. 6), rebuilt from interlocking layers: the Dirichlet region of `(1/6, 1/3, 0)` in the orbit of the p4g points
`(a, 1/2 - a)`, `(a - 1/2, a)`, `(-a, a - 1/2)`, `(1/2 - a, -a)` (`a = 1/6`), the second and fourth raised by one layer of height `h`,
`h^2 = 1/20`; in the coordinates `(x, y, z/h)` (rational corners; the same numbers of faces, edges and corners) -/
def goldberg13I : Set Space := convexHull ℝ {!₂[(-13/80), (27/80), 0], !₂[(-7/80), (33/80), (-1)], !₂[(-7/80), (33/80), 1], !₂[(-3/50), (3/100), 0], !₂[0, 0, (-1/2)], !₂[0, 0, (1/2)], !₂[(3/100), (3/50), (-1)], !₂[(3/100), (3/50), 1], !₂[(3/50), (-3/100), 0], !₂[(7/80), (47/80), (-1)], !₂[(7/80), (47/80), 1], !₂[(13/80), (53/80), 0], !₂[(27/80), (13/80), (-1)], !₂[(27/80), (13/80), 1], !₂[(33/80), (7/80), 0], !₂[(11/25), (47/100), (-1)], !₂[(11/25), (47/100), 1], !₂[(47/100), (14/25), 0], !₂[(1/2), (1/2), (-1/2)], !₂[(1/2), (1/2), (1/2)], !₂[(53/100), (11/25), 0]}

/-- **13-I-0** (Goldberg 1979, Fig. 7), rebuilt in the same way with `a = 1/8`, `h^2 = 1/4`; coordinates `(x, y, z/h)` -/
def goldberg13I0 : Set Space := convexHull ℝ {!₂[(-1/3), (1/6), 0], !₂[(-3/10), (1/10), 0], !₂[0, 0, (-1/2)], !₂[0, 0, (1/2)], !₂[0, (1/2), (-1)], !₂[0, (1/2), 1], !₂[(1/10), (3/10), (-1)], !₂[(1/10), (3/10), 1], !₂[(1/6), (1/3), (-1)], !₂[(1/6), (1/3), 1], !₂[(1/5), (2/5), (-1)], !₂[(1/5), (2/5), 1], !₂[(3/10), (-1/10), 0], !₂[(1/3), (5/6), 0], !₂[(2/5), (4/5), 0], !₂[(1/2), 0, 0], !₂[(1/2), (1/2), (-1/2)], !₂[(1/2), (1/2), (1/2)], !₂[(3/5), (1/5), 0]}

/-- **9-XIII**: the half of 13-I-0 by the horizontal mirror `z = 0` -/
def goldberg9XIII : Set Space := goldberg13I0 ∩ {z | inner ℝ (!₂[0, 0, 1] : Space) z ≤ 0}

/-- **9-XIV**: the half of 13-I-0 by the vertical mirror `x + y = 1/2` -/
def goldberg9XIV : Set Space := goldberg13I0 ∩ {z | inner ℝ (!₂[1, 1, 0] : Space) z ≤ (1/2)}

/-- **9-XV**: the half of 13-I by the horizontal mirror `z = 0` -/
def goldberg9XV : Set Space := goldberg13I ∩ {z | inner ℝ (!₂[0, 0, 1] : Space) z ≤ 0}

/-- **9-XVI**: the half of 13-I by the vertical mirror `x + y = 1/2` -/
def goldberg9XVI : Set Space := goldberg13I ∩ {z | inner ℝ (!₂[1, 1, 0] : Space) z ≤ (1/2)}

/-- not in Goldberg's table (11124-2(10), 19 edges): the half of 9-XXIII by the plane `-2y + z = 1/4` through its 2-fold axis -/
def ennea11124_2_10 : Set Space := goldberg9XXIII ∩ {z | inner ℝ (!₂[0, (-2), 1] : Space) z ≤ (1/4)}
/-- not in Goldberg's table (10053-119, 18 edges): the half of 9-XXIV by the plane `x - y + z = 1/4` through its 2-fold axis -/
def ennea10053_119 : Set Space := goldberg9XXIV ∩ {z | inner ℝ (!₂[1, (-1), 1] : Space) z ≤ (1/4)}
/-- not in Goldberg's table (153-127, 17 edges): the Dirichlet region of the point `(0, 0, 1/8)` in its orbit under I2_13 (no. 199) -/
def ennea153_127 : Set Space := convexHull ℝ {!₂[(-1/3), (-1/6), (1/6)], !₂[(-5/16), 0, (1/4)], !₂[(-1/4), (-1/4), (1/4)], !₂[(-1/4), (-3/16), 0], !₂[(-1/4), 0, 0], !₂[(-1/4), (1/4), (1/4)], !₂[(-1/6), (-1/6), (-1/6)], !₂[0, (-1/4), 0], !₂[(1/4), (-1/4), (1/4)], !₂[(1/4), (1/4), (1/4)]}

/-- `Σ (k + 3) c_k`: the number of sides (or of edge ends) from counts listed triangles (degree 3) first -/
def p5wsum (l : List ℕ) : ℕ := ((List.range l.length).zip l).foldr (fun p s => (p.1 + 3) * p.2 + s) 0

/-- **Goldberg's table (1982), as printed**: edges, face counts (triangles first), vertex counts (degree 3 first), and
whether a Brückner number is printed; rows in the order 9-I-1, 9-I-2, 9-I-3, 9-II, 9-II-0, 9-III, 9-IV, 9-V, 9-VI, 9-VII, 9-VIII, 9-IX, 9-IX-0, 9-X, 9-X-1, 9-X-2, 9-XI-1, 9-XI-2, 9-XI-0, 9-XII, 9-XII-0, 9-XIII, 9-XIV, 9-XV, 9-XVI, 9-XVII, 9-XVIII, 9-XIX, 9-XX, 9-XXI, 9-XXI-1, 9-XXII, 9-XXII-1, 9-XXIII, 9-XXIV, 9-XXV, 9-XXVI, 9-XXVII, 9-XXVIII, 9-XXIX, 9-XXX -/
def p5Table : List (ℕ × List ℕ × List ℕ × Bool) := [
  (16, [4, 5], [4, 5], false),
  (16, [4, 5], [4, 5], false),
  (16, [4, 5], [4, 5], false),
  (16, [4, 5], [4, 5], false),
  (15, [6, 3], [3, 4, 1], false),
  (21, [3, 2, 2, 0, 1, 1], [14], true),
  (21, [0, 3, 6], [14], true),
  (21, [2, 3, 0, 4], [14], true),
  (18, [3, 3, 3], [8, 3], false),
  (17, [4, 4, 0, 1], [8, 0, 2], false),
  (19, [5, 0, 1, 3], [10, 2], false),
  (19, [3, 3, 1, 2], [11, 0, 1], false),
  (18, [3, 3, 3], [9, 1, 1], false),
  (20, [0, 5, 4], [12, 1], false),
  (18, [1, 7, 1], [8, 3], false),
  (16, [4, 5], [4, 5], false),
  (20, [0, 5, 4], [12, 1], false),
  (19, [0, 7, 2], [10, 2], false),
  (16, [4, 5], [4, 5], false),
  (19, [4, 2, 0, 3], [10, 2], false),
  (16, [4, 5], [4, 5], false),
  (20, [3, 1, 4, 0, 1], [12, 1], false),
  (19, [3, 1, 5], [10, 2], false),
  (21, [2, 1, 5, 0, 1], [14], true),
  (21, [0, 3, 6], [14], true),
  (19, [2, 4, 2, 1], [10, 2], false),
  (17, [5, 1, 3], [6, 4], false),
  (20, [3, 2, 1, 3], [12, 1], false),
  (17, [5, 2, 1, 1], [7, 2, 1], false),
  (16, [5, 3, 1], [4, 5], false),
  (19, [0, 7, 2], [10, 2], false),
  (17, [3, 5, 1], [6, 4], false),
  (19, [0, 7, 2], [10, 2], false),
  (17, [4, 3, 2], [6, 4], false),
  (15, [6, 3], [4, 2, 2], false),
  (15, [6, 3], [5, 0, 3], false),
  (17, [2, 7], [7, 2, 1], false),
  (19, [0, 8, 0, 1], [10, 2], false),
  (19, [2, 5, 1, 0, 1], [10, 2], false),
  (18, [4, 3, 1, 0, 1], [9, 1, 1], false),
  (17, [4, 4, 0, 1], [6, 4], false)]

end Enneahedra

namespace Enneahedra

/-- the union of four 7-XXIX of pinwheel fraction `f` (Part III's sixth `pin3 f 0` of the equilateral triangular prism, its mirror
image in a side, and the mirror images of both in the base plane), in the frame of `union9XXX` (prism axis along `(1,1,1)`); the
member `f = 1/4` is `union9XXX` -/
def union9XXXf (f : ℝ) : Set Space := convexHull ℝ {!₂[0, 0, 0], !₂[1, -1, 0], !₂[0, -1, 1], !₂[2 - 2 * f, f, 1 + f], !₂[-2, -2, -2], !₂[-1, -3, -2], !₂[-2, -3, -1], !₂[-2 - 2 * f, f - 4, f - 3], !₂[-f, 2 * f - 2, -1 - f], !₂[2 * f - 2, -f - 1, -f], !₂[-f, -2 - f, 2 * f - 1]}

/-- **9-XXX of pinwheel fraction `f`: half of the twelve-faced union of four 7-XXIX** by the plane `-x - 4y + 2z = 6` through
its 2-fold axis (the plane of `goldberg9XXX`, the same for every `f`) -/
def goldberg9XXXf (f : ℝ) : Set Space :=
  union9XXXf f ∩ {z | inner ℝ (!₂[-1, -4, 2] : Space) z ≤ 6}

end Enneahedra

-- END DEFINITIONS

namespace Enneahedra

open Set

theorem goldberg9I1_fillsSpace : FillsSpace goldberg9I1 := by sorry
theorem goldberg9I2_fillsSpace : FillsSpace goldberg9I2 := by sorry
theorem goldberg9I3_fillsSpace : FillsSpace goldberg9I3 := by sorry
theorem goldberg9II_fillsSpace (lam : ℝ) (hl : 0 < lam) : FillsSpace (goldberg9II lam) := by sorry
theorem goldberg9II0_fillsSpace (lam : ℝ) (hl : 0 < lam) : FillsSpace (goldberg9II0 lam) := by sorry
theorem goldberg9III_fillsSpace {w b c L dx : ℝ} (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) : FillsSpace (goldberg9III w b c L dx) := by sorry
theorem goldberg9IV_fillsSpace : FillsSpace goldberg9IV := by sorry
theorem goldberg9V_fillsSpace : FillsSpace goldberg9V := by sorry
theorem goldberg9VI_fillsSpace : FillsSpace goldberg9VI := by sorry
theorem goldberg9VII_fillsSpace : FillsSpace goldberg9VII := by sorry
theorem goldberg9VIII_fillsSpace : FillsSpace goldberg9VIII := by sorry
theorem goldberg9IX_fillsSpace : FillsSpace goldberg9IX := by sorry
theorem goldberg9IX0_fillsSpace : FillsSpace goldberg9IX0 := by sorry
theorem goldberg9X_fillsSpace {a b u w L : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hw : 0 < w) (hL : 0 ≤ L) : FillsSpace (goldberg9X a b u w L) := by sorry
theorem goldberg9X1_fillsSpace {a b u w L : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hw : 0 < w) (hL : 0 ≤ L) : FillsSpace (goldberg9X1 a b u w L) := by sorry
theorem goldberg9XI0_fillsSpace : FillsSpace goldberg9XI0 := by sorry
theorem goldberg9XI1_fillsSpace : FillsSpace goldberg9XI1 := by sorry
theorem goldberg9XI2_fillsSpace : FillsSpace goldberg9XI2 := by sorry
theorem goldberg9XII_fillsSpace {u L p q : ℝ} (hu : 0 < u) (hL : 0 ≤ L) (hp : p ≠ 0) (hq : q ≠ 0) : FillsSpace (goldberg9XII u L p q) := by sorry
theorem goldberg13I_fillsSpace : FillsSpace goldberg13I := by sorry
theorem goldberg13I0_fillsSpace : FillsSpace goldberg13I0 := by sorry
theorem goldberg9XIII_fillsSpace : FillsSpace goldberg9XIII := by sorry
theorem goldberg9XIV_fillsSpace : FillsSpace goldberg9XIV := by sorry
theorem goldberg9XV_fillsSpace : FillsSpace goldberg9XV := by sorry
theorem goldberg9XVI_fillsSpace : FillsSpace goldberg9XVI := by sorry
theorem goldberg9XVII_fillsSpace {a : ℝ} (ha : 0 < a) : FillsSpace (Octahedra.stretch111 a '' goldberg9XVII) := by sorry
theorem goldberg9XVIII_fillsSpace {a : ℝ} (ha : 0 < a) : FillsSpace (Octahedra.stretch111 a '' goldberg9XVIII) := by sorry
theorem goldberg9XIX_fillsSpace : FillsSpace goldberg9XIX := by sorry
theorem goldberg9XX_fillsSpace : FillsSpace goldberg9XX := by sorry
theorem goldberg9XXI_fillsSpace : FillsSpace goldberg9XXI := by sorry
theorem goldberg9XXI1_fillsSpace : FillsSpace goldberg9XXI1 := by sorry
theorem goldberg9XXII_fillsSpace : FillsSpace goldberg9XXII := by sorry
theorem goldberg9XXII1_fillsSpace : FillsSpace goldberg9XXII1 := by sorry
theorem goldberg10XXIII_fillsSpace : FillsSpace goldberg10XXIII := by sorry
theorem goldberg8XXXIX_fillsSpace : FillsSpace goldberg8XXXIX := by sorry
theorem goldberg9XXX_fillsSpace {a : ℝ} (ha : 0 < a) : FillsSpace (Octahedra.stretch111 a '' goldberg9XXX) := by sorry
theorem goldberg9XXXf_fillsSpace {f a : ℝ} (hf0 : 0 < f) (hf1 : f < 1 / 2) (ha : 0 < a) : FillsSpace (Octahedra.stretch111 a '' goldberg9XXXf f) := by sorry
theorem goldberg9XXXf_quarter : goldberg9XXXf (1 / 4) = goldberg9XXX := by sorry
theorem goldberg9XXXf_control : goldberg9XXXf (1 / 3) ≠ goldberg9XXX := by sorry
theorem goldberg9XXIII_fillsSpace : FillsSpace goldberg9XXIII := by sorry
theorem goldberg9XXIV_fillsSpace : FillsSpace goldberg9XXIV := by sorry
theorem goldberg9XXV_fillsSpace : FillsSpace goldberg9XXV := by sorry
theorem goldberg9XXVI_fillsSpace : FillsSpace goldberg9XXVI := by sorry
theorem goldberg9XXVII_fillsSpace : FillsSpace goldberg9XXVII := by sorry
theorem goldberg9XXVIII_fillsSpace : FillsSpace goldberg9XXVIII := by sorry
theorem goldberg9XXIX_fillsSpace : FillsSpace goldberg9XXIX := by sorry
theorem further_fillsSpace : FillsSpace ennea11124_2_10 ∧ FillsSpace ennea10053_119 ∧ FillsSpace ennea153_127 := by sorry
theorem p5Table_length : p5Table.length = 41 := by sorry
theorem p5Table_rows : ∀ r ∈ p5Table, r.2.1.sum = 9 ∧ p5wsum r.2.1 = 2 * r.1 ∧ r.2.2.1.sum + 7 = r.1 ∧ p5wsum r.2.2.1 = 2 * r.1 := by sorry
theorem p5Table_bruckner : ∀ r ∈ p5Table, r.2.2.2 = true → r.2.2.1 = [14] := by sorry
theorem p5Table_formulas : (p5Table.map fun r => (r.2.1, r.2.2.1)).dedup.length = 31 := by sorry
theorem p5Table_formulas_ne_thirty : (p5Table.map fun r => (r.2.1, r.2.2.1)).dedup.length ≠ 30 := by sorry
theorem p5_control_edges : p5wsum [0, 3, 6] ≠ 2 * 22 := by sorry

end Enneahedra

end GoldbergRevisited
