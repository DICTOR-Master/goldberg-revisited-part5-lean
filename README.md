# Goldberg's Space-Filling Enneahedra in Lean

A Lean 4 / Mathlib formalisation of **Theorem 1 of DICTO's Part V paper**, *Goldberg's Space-Fillers Revisited: Knowns
and Unknowns. Part V: The Enneahedra* (draft, 23 December 2026), for twenty-five of the thirty rebuilt symbols, and of
the table facts of its Section 5.

**Known, new, and the question answered.** Michael Goldberg tabulated the known convex space-filling enneahedra in *On
the space-filling enneahedra* (Geom. Dedicata 12 (1982) 297–306): forty-one symbols, 9-I-1 to 9-XXX, each a part of a
solid that fills space or a join of pieces of a tiling. New: a machine-checked proof that **twenty-five of the rebuilt
symbols fill space**, under the strict definition of Parts I to IV (compact convex body with non-empty interior,
countably many isometric copies, cover, pairwise disjoint interiors, locally finite), and the kernel's check of the
arithmetic of every printed row: the table has 31 different formulas, not the 30 the text says. Question answered:
do these symbols of Goldberg's table fill space? Yes, as stated.

This entry extends DICTO's Part I to Part IV entries: their definitions and library are carried over unchanged; the
Part I to IV definitions open the definitions block of `Challenge.lean`, the Part V definitions follow in the
namespace `GoldbergRevisited.Enneahedra`. The whole block is one verbatim stretch of `GoldbergRevisited/Statement.lean`
(the Parts I-II block, then the namespaces Octahedra and Enneahedra), so that Lean's auxiliary proof constants get the
same names in `Challenge` and `Solution`; the comparator matches them by name.

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code, Opus); see `formalization.yaml`,
section `automation`.

## The result

31 theorems in `Challenge.lean` (statements, `sorry`) and `Solution.lean` (proofs from the library):

- `goldberg9I1_fillsSpace`: 9-I-1: the arm of the deformed seven-cube star (Part III's capped prism, box height 2), as rebuilt, one member.
- `goldberg9I2_fillsSpace`: 9-I-2: the arm of the thirteen-cube star (box height 4), as rebuilt, one member.
- `goldberg9I3_fillsSpace`: 9-I-3: the arm of the four-cube star (box height 1), as rebuilt, one member.
- `goldberg9II_fillsSpace`: 9-II: the half z <= 0 of the pencil cube stretched by every lam > 0 along (1, 1, 1).
- `goldberg9II0_fillsSpace`: 9-II-0: the half of the pencil cube by the plane through two opposite corners, stretched by every lam > 0 along (1, 1, 1).
- `goldberg9III_fillsSpace`: 9-III: the half of every right or inclined symmetric hexagonal prism (w, b, c, L > 0, every shear dx) by a central plane cutting both bases.
- `goldberg9IV_fillsSpace`: 9-IV: the quarter of the truncated octahedron by the planes y = z and y = -z, as rebuilt, one member.
- `goldberg9V_fillsSpace`: 9-V: the quarter of the truncated octahedron by the planes z = 0 and x = 3y, as rebuilt, one member.
- `goldberg9VI_fillsSpace`: 9-VI: the quarter of 16-I nearest one hexagon, as rebuilt, one member.
- `goldberg9VII_fillsSpace`: 9-VII: the half of the ten-of-diamonds by the plane x = 3y through its axis, as rebuilt, one member.
- `goldberg9VIII_fillsSpace`: 9-VIII: the third of 16-I by half-planes from its 3-fold axis, as rebuilt, one member.
- `goldberg9IX_fillsSpace`: 9-IX: the third of 13-III by half-planes from its 3-fold axis (triangular frame), as rebuilt, one member.
- `goldberg9IX0_fillsSpace`: 9-IX-0: the third of 13-III-0 (triangular frame), as rebuilt, one member.
- `goldberg9X_fillsSpace`: 9-X and 9-X-2: the half z <= 0 of the rectangular cell 12-II, every a, b, u, w > 0, L >= 0 (L = 0: 9-X-2).
- `goldberg9X1_fillsSpace`: 9-X-1: the half of 12-II by a plane through its axis x, every a, b, u, w > 0, L >= 0.
- `goldberg9XI0_fillsSpace`: 9-XI-0: the half z <= 0 of the trapezoidal cell 12-V-0 (its tiling by congruent layers built here), as rebuilt, one member.
- `goldberg9XI1_fillsSpace`: 9-XI-1: the half z <= 0 of the trapezoidal cell 12-V, as rebuilt, one member.
- `goldberg9XI2_fillsSpace`: 9-XI-2: the half of 12-V by the plane 4x = 3z through its 2-fold axis, as rebuilt, one member.
- `goldberg9XII_fillsSpace`: 9-XII and 9-XII-0: the half y <= 0 of the rhombic cell 12-III, every u > 0, L >= 0, p, q != 0 (L = 0: 9-XII-0).
- `goldberg9XIX_fillsSpace`: 9-XIX: the half of the ten-faced third of the truncated octahedron by the plane x + y = z, as rebuilt, one member.
- `goldberg9XX_fillsSpace`: 9-XX: the half of the eleven-faced half of 16-I by the plane y = -3z, as rebuilt, one member.
- `goldberg9XXI_fillsSpace`: 9-XXI: the join of the eighth pin (1/4) 0 (7-XXVII) with its mirror image, as rebuilt, one member.
- `goldberg9XXI1_fillsSpace`: 9-XXI-1: the join of the eighth pin (1/4) (1/2) (7-XXVII-1) with its mirror image, as rebuilt, one member.
- `goldberg9XXII_fillsSpace`: 9-XXII: the half of the eleven-faced union of four 7-XXVII by the plane 2x - z = 3, as rebuilt, one member.
- `goldberg9XXII1_fillsSpace`: 9-XXII-1: the half of the eleven-faced union of four 7-XXVII-1 by the plane x/2 - 3z = 5, as rebuilt, one member.
- `p5Table_length`: Section 5: the table as transcribed has forty-one rows.
- `p5Table_rows`: Section 5: every row has nine faces, face sides summing to twice the edges, vertices = edges - 7, vertex degrees summing to twice the edges.
- `p5Table_bruckner`: Section 5: the five rows with a Brueckner number are simple with fourteen vertices.
- `p5Table_formulas`: Section 5, disagreement 2: the table has 31 different polyhedron formulas.
- `p5Table_formulas_ne_thirty`: Section 5, disagreement 2: not 30, as Goldberg's text says.
- `p5_control_edges`: Section 5: negative control, a row with one edge more fails the edge sum.

Not formalised: 9-XIII to 9-XVI (the parents 13-I and 13-I-0 not rebuilt); 9-XXIII to 9-XXIX (Koch's Dirichlet regions, no coordinates); 9-XVII, 9-XVIII and 9-XXX (rebuilt and shown to fill space in exact computation, Section 4.9 of the paper; their pieces need motions by 120-degree turns, and the library's tiling certificate takes rational orthogonal motions only); the other members of the one-member families; the edge counts and face-vertex formulas of the rebuilt solids (exact Python checks, not Lean); Brueckner's numbers themselves; whether Goldberg's list is complete (open); the identification of each rebuilt solid with Goldberg's drawing (Table 1 and Section 4 of the paper give the reading).

## Checking

`lake build` builds the library, `Challenge` and `Solution`; `python3 scripts/compare_statements.py Challenge.lean
Solution.lean .` checks that the statements and definitions agree word for word; `scripts/verify-comparator.sh` runs
the comparator. Axioms: only `propext`, `Classical.choice`, `Quot.sound`.

The statements and proofs were written with an AI agent (Claude Code, Opus); no independent human line-by-line audit; the
paper has not had human peer review.

Submission, when the author decides: <https://submit.palomar-registry.org/>.

## Credits

Goldberg (1976, 1979, 1981, 1982) for the pieces and constructions; Federico, Brückner, Grace and Koch as cited in the
paper. Mathlib and the Lean FRO toolchain.

## Licence

Apache-2.0 (code). The paper is CC BY-SA 4.0.
