# Goldberg's Space-Filling Enneahedra in Lean

A Lean 4 / Mathlib formalisation of **the space-filling part of Theorem 1 of DICTO's Part V paper**, *Goldberg's
Space-Fillers Revisited: Knowns and Unknowns. Part V: The Enneahedra* (paper #140, version 2, 28 December 2026,
DICTO DOI: 10.5281/zenodo.25718870; all versions: 10.5281/zenodo.25677903), for the solid rebuilt for each of the
forty-one symbols, and of the table facts of its Section 5. The other part of Theorem 1, that each rebuilt solid is a
convex enneahedron with Goldberg's printed number of edges and face-vertex formula, is exact computation in the paper
and is not formalised.

**Known, new, and the question answered.** Michael Goldberg tabulated the known convex space-filling enneahedra in *On
the space-filling enneahedra* (Geom. Dedicata 12 (1982) 297–306): forty-one symbols, 9-I-1 to 9-XXX, each a part of a
solid that fills space, a join of pieces of a tiling, or one of E. Koch's Dirichlet regions. New: a machine-checked proof that **the
solid rebuilt for each of the forty-one symbols fills space** (thirty-nine theorems; 9-X-2 and 9-XII-0 are the members L = 0 of
the statements for 9-X and 9-XII; nine theorems hold for every parameter value in their hypotheses, the other thirty symbols are
proved for one stated member each; 9-XXX also for every pinwheel fraction 0 < f < 1/2, version 3), under the strict definition of Parts I to IV (compact convex body with non-empty interior,
countably many isometric copies, cover, pairwise disjoint interiors, locally finite), and the kernel's check of the
arithmetic of every printed row as transcribed: the table has 31 different formulas, not the 30 the text says. Question answered:
does the solid rebuilt for each symbol of Goldberg's table fill space? Yes, as stated below. That a rebuilt solid is the solid
of Goldberg's symbol is the paper's reading and is not a Lean statement.

This entry extends DICTO's Part I to Part IV entries. The Part V definitions are in the namespace
`GoldbergRevisited.Enneahedra`.
The definitions block opens with the Parts I-II block (the definitions of DICTO's Part I and Part II entries as
registered, word for word) and a namespace `Octahedra` taken from DICTO's Part IV entry: 87 definitions of that
entry's namespace `Octahedra`, their terms word for word (some docstrings are worded differently), and `axisMap`, a
definition from an earlier commit of that entry that no statement here uses. It gives the Part III parents used here,
the capped prisms, the pinwheel pieces, the truncated octahedron and the hexagonal prism, by corner lists, not in the
wording of the Part III entry. The block also holds definitions of those entries that no statement here uses (the
pentahedra and hexahedra of Parts I and II and most octahedra of Part IV); their terms are carried unchanged. The
library modules of Parts I to IV that the proofs use are carried in `GoldbergRevisited/` (the lane imports of
`scripts/chain_all.py` only order the build). One statement is shared with the Part IV entry:
`goldberg9III_fillsSpace` is the instance n = (0, 3, -2), d = -L of its `goldberg8IV_fillsSpace` (every central plane
of the hexagonal prism). The proofs of `goldberg9I1_fillsSpace`, `goldberg9I2_fillsSpace`, `goldberg9I3_fillsSpace`
and `goldberg9VI_fillsSpace` are library lemmas of Parts III and IV (`capPrism2_fillsSpace`, `capPrism4_fillsSpace`,
`capPrism1_fillsSpace`, `cell16Quarter_fillsSpace`), which are not compared theorems of those entries. For 9-XXX at
every pinwheel fraction (version 3), the modules P4CutHull, P4CutCert, P7Quad (a part of P7Type3) and P7XMedGen,
P7XMedTile, P7XMedCut and P7XMedFill (its first part) are vendored, with credit in each header, from DICTO's Part VII
entry (goldberg-revisited-part7-lean, branch v2-twelve-x, commit 459fe6e), whose tiling of the union of four 7-XXIX is
used.
The definitions block is one verbatim stretch of `GoldbergRevisited/Statement.lean`
(the Parts I-II block, then the namespaces Octahedra and Enneahedra), so that Lean's auxiliary proof constants get the
same names in `Challenge` and `Solution`; the comparator matches them by name. Version 3 adds a second namespace
Enneahedra block (`union9XXXf`, `goldberg9XXXf`), word for word that of `GoldbergRevisited/Statement5f.lean`, a module of its
own so that `Statement.lean` and the library build as in version 2; that module first fills Lean's cache of auxiliary
theorems with those of `Statement.lean`, so that its two definitions use the same auxiliary constants as in `Challenge.lean`.

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code, Opus); see `formalization.yaml`,
section `automation`.

## The result

53 theorems in `Challenge.lean` (statements, `sorry`) and `Solution.lean` (proofs from the library):

- `goldberg9I1_fillsSpace`: 9-I-1: the arm of the seven-cube star cluster (Part III's capped prism, box height 2), as rebuilt, one member.
- `goldberg9I2_fillsSpace`: 9-I-2: the arm of the thirteen-cube star (box height 4), as rebuilt, one member.
- `goldberg9I3_fillsSpace`: 9-I-3: the arm of the four-cube star (box height 1), as rebuilt, one member.
- `goldberg9II_fillsSpace`: 9-II: the half z >= 0 of the pencil cube stretched by every lam > 0 along (1, 1, 1).
- `goldberg9II0_fillsSpace`: 9-II-0: the half x + y <= 2z of the pencil cube stretched by every lam > 0 along (1, 1, 1); the plane passes through the two opposite corners on that axis.
- `goldberg9III_fillsSpace`: 9-III: the half of every right or inclined symmetric hexagonal prism (w, b, c, L > 0, every shear dx) by the plane 3y - 2z = -L through its centre (it cuts both bases when L < 3(b + c)); one plane for each prism. The statement is the instance n = (0, 3, -2), d = -L of `goldberg8IV_fillsSpace` of DICTO's Part IV entry, which is for every central plane.
- `goldberg9IV_fillsSpace`: 9-IV: the quarter of the truncated octahedron by the planes y = z and y = -z, as rebuilt, one member.
- `goldberg9V_fillsSpace`: 9-V: the quarter of the truncated octahedron by the planes z = 0 and x = 3y, as rebuilt, one member.
- `goldberg9VI_fillsSpace`: 9-VI: the quarter of 16-I nearest one of its four corners of degree 3 (the corner (2, 2, 2)), as rebuilt, one member.
- `goldberg9VII_fillsSpace`: 9-VII: the half of the ten-of-diamonds by the plane x = 3y through its axis, as rebuilt, one member.
- `goldberg9VIII_fillsSpace`: 9-VIII: the third of 16-I by half-planes from its 3-fold axis, as rebuilt, one member.
- `goldberg9IX_fillsSpace`: 9-IX: the third of 13-III by half-planes from its 3-fold axis (triangular frame), as rebuilt, one member.
- `goldberg9IX0_fillsSpace`: 9-IX-0: the third of 13-III-0 (triangular frame), as rebuilt, one member.
- `goldberg9X_fillsSpace`: 9-X and 9-X-2: the half z >= 0 of the rectangular cell 12-II, every a, b, u, w > 0, L >= 0 (L = 0: 9-X-2).
- `goldberg9X1_fillsSpace`: 9-X-1: the half of 12-II by the plane 2y = 3z through its axis x, every a, b, u, w > 0, L >= 0; one plane for each cell.
- `goldberg9XI0_fillsSpace`: 9-XI-0: the half z <= 0 of the trapezoidal cell 12-V-0 (its tiling by congruent layers built here), as rebuilt, one member.
- `goldberg9XI1_fillsSpace`: 9-XI-1: the half z <= 0 of the trapezoidal cell 12-V, as rebuilt, one member.
- `goldberg9XI2_fillsSpace`: 9-XI-2: the half of 12-V by the plane 4x = 3z through its 2-fold axis, as rebuilt, one member.
- `goldberg9XII_fillsSpace`: 9-XII and 9-XII-0: the half y <= 0 of the rhombic cell 12-III, every u > 0, L >= 0, p, q != 0 (L = 0: 9-XII-0).
- `goldberg13I_fillsSpace`: 13-I (the parent of 9-XV and 9-XVI): the convex hull of the exact corners of the Dirichlet region of (1/6, 1/3, 0) in the orbit of the p4g points (a, 1/2 - a), (a - 1/2, a), (-a, a - 1/2), (1/2 - a, -a), a = 1/6, the second and fourth raised by one layer, h^2 = 1/20 (by exact computation, not Lean: the hull is that region, with 1(10)20-1(20) and 32 edges). Rebuilt from Goldberg's top views (1979, Figs. 6 and 7) as interlocking layers, in the coordinates (x, y, z/h) where the corners are rational; one member.
- `goldberg13I0_fillsSpace`: 13-I-0 (the parent of 9-XIII and 9-XIV): the same construction with a = 1/8, h^2 = 1/4 (by exact computation, not Lean: 850-3(16), 30 edges). Rebuilt from Goldberg's top views (1979, Figs. 6 and 7) as interlocking layers, in the coordinates (x, y, z/h) where the corners are rational; one member.
- `goldberg9XIII_fillsSpace`: 9-XIII: the half of the stated 13-I-0 by its horizontal mirror z = 0; one member (by exact computation, not Lean: 10413-1(12), 20 edges).
- `goldberg9XIV_fillsSpace`: 9-XIV: the half of the stated 13-I-0 by its vertical mirror x + y = 1/2; one member (by exact computation, not Lean: 513-2(10), 19 edges).
- `goldberg9XV_fillsSpace`: 9-XV: the half of the stated 13-I by its horizontal mirror z = 0; one member (by exact computation, not Lean: 10512-(14), 21 edges).
- `goldberg9XVI_fillsSpace`: 9-XVI: the half of the stated 13-I by its vertical mirror x + y = 1/2; one member (by exact computation, not Lean: 630-(14), 21 edges).
- `goldberg9XVII_fillsSpace`: 9-XVII: 8-XXVII (Part III's 7-XXIX with f = 1/4 cut by the regular hexagonal prism of inradius 1/2) joined with its mirror image in its base, equal heights; the member of height sqrt 6/2 (circumradius 1), given scaled by sqrt 2 with the prism axis along (1, 1, 1), and every image of it under the stretch by a > 0 along that axis (every height of the prism; f = 1/4 and equal heights of the two parts only).
- `goldberg9XVIII_fillsSpace`: 9-XVIII: 8-XXVII-0 (8-XXVII with f = 1/4 without its bottom prism) joined with its mirror image in its base, equal heights; the same position and scale, and every stretch by a > 0 along the axis (every height of the prism; f = 1/4 and equal heights of the two parts only).
- `goldberg9XIX_fillsSpace`: 9-XIX: the half of the ten-faced third of the truncated octahedron by the plane x + y = z, as rebuilt, one member.
- `goldberg9XX_fillsSpace`: 9-XX: the half of the eleven-faced half of 16-I by the plane y = -3z, as rebuilt, one member.
- `goldberg9XXI_fillsSpace`: 9-XXI: the join of the eighth pin (1/4) 0 (7-XXVII) with its mirror image, as rebuilt, one member.
- `goldberg9XXI1_fillsSpace`: 9-XXI-1: the join of the eighth pin (1/4) (1/2) (7-XXVII-1) with its mirror image, as rebuilt, one member.
- `goldberg9XXII_fillsSpace`: 9-XXII: the half of the eleven-faced union of four 7-XXVII by the plane 2x - z = 3, as rebuilt, one member.
- `goldberg9XXII1_fillsSpace`: 9-XXII-1: the half of the eleven-faced union of four 7-XXVII-1 by the plane x/2 - 3z = 5, as rebuilt, one member.
- `goldberg10XXIII_fillsSpace`: 10-XXIII: the half of the eleven-faced union of four 7-XXVII behind 9-XXII by the plane x - 2z = 3 through its 2-fold axis, as rebuilt, one member (by exact computation, not Lean: ten faces, 10144-48, 20 edges).
- `goldberg8XXXIX_fillsSpace`: 8-XXXIX: the half of the same union by the plane x - z = 2 through its 2-fold axis, as rebuilt, one member (by exact computation, not Lean: eight faces, 143-36, 15 edges).
- `goldberg9XXX_fillsSpace`: 9-XXX: the half of the twelve-faced union of four 7-XXIX (f = 1/4, two of each hand) by the plane -x - 4y + 2z = 6 through its 2-fold axis; the member of height sqrt 6/2, given scaled by sqrt 2 with the prism axis along (1, 1, 1), and every stretch by a > 0 along that axis (every height of the prism; f = 1/4 only).
- `goldberg9XXXf_fillsSpace`: 9-XXX for every pinwheel fraction 0 < f < 1/2 and every height (version 3): the half of the twelve-faced union union9XXXf f of four 7-XXIX of fraction f (two of each hand) by the plane -x - 4y + 2z = 6 through its 2-fold axis (the plane of goldberg9XXX, the same for every f), in the frame of goldberg9XXX, and every stretch by a > 0 along the prism axis. From the tiling of the union of four pieces by DICTO's Part VII entry (modules vendored), carried to this frame by a linear map that sends the six motions of the prism to rational isometries, and the half-turn about the axis (by exact computation, not Lean: nine faces, 1044-46, 17 edges, for 0 < f < 1/2; at f = 1/2 the piece has six faces and the half eight, 143-36).
- `goldberg9XXXf_quarter`: Positive twin of the control below: the member f = 1/4 of the family is goldberg9XXX, the solid of goldberg9XXX_fillsSpace.
- `goldberg9XXXf_control`: Negative control: the member f = 1/3 is not goldberg9XXX (its corner (4/3, 1/3, 4/3) lies above z = 5/4, the top of goldberg9XXX).
- `goldberg9XXIII_fillsSpace`: 9-XXIII (Koch 9/10-1): the convex hull of the exact corners of the Dirichlet region of the point (0, 0, 1/4) in its orbit under the cubic space group I4_132 (no. 214; cubic cell edge 1) (by exact computation, not Lean: 234-46, 17 edges). Matched to Koch's polyhedron of that number (Dissertation, Marburg 1972; Koch and Fischer, Z. Kristallogr. 135 (1972) 73) by Goldberg's formula, number of edges and symmetry; neither the match nor that the hull is the Dirichlet region is a Lean statement; one member.
- `goldberg9XXIV_fillsSpace`: 9-XXIV (Koch 9/8-1): the convex hull of the exact corners of the Dirichlet region of the point (1/12, 1/4, 5/12) in its orbit under I432 (no. 211) (by exact computation, not Lean: 36-224, 15 edges). Matched to Koch's polyhedron of that number (Dissertation, Marburg 1972; Koch and Fischer, Z. Kristallogr. 135 (1972) 73) by Goldberg's formula, number of edges and symmetry; neither the match nor that the hull is the Dirichlet region is a Lean statement; one member.
- `goldberg9XXV_fillsSpace`: 9-XXV (Koch 9/8-2): the convex hull of the exact corners of the Dirichlet region of the point (1/12, 1/6, 1/4) in its orbit under Fm-3c (no. 226, origin at a point of site symmetry 432) (by exact computation, not Lean: 36-305, 15 edges). Matched to Koch's polyhedron of that number (Dissertation, Marburg 1972; Koch and Fischer, Z. Kristallogr. 135 (1972) 73) by Goldberg's formula, number of edges and symmetry; neither the match nor that the hull is the Dirichlet region is a Lean statement; one member.
- `goldberg9XXVI_fillsSpace`: 9-XXVI (Koch 9/10-2): the convex hull of the exact corners of the Dirichlet region of the point (1/12, 1/3, 1/3) in its orbit under I-43m (no. 217) (by exact computation, not Lean: 72-127, 17 edges). Matched to Koch's polyhedron of that number (Dissertation, Marburg 1972; Koch and Fischer, Z. Kristallogr. 135 (1972) 73) by Goldberg's formula, number of edges and symmetry; neither the match nor that the hull is the Dirichlet region is a Lean statement; one member.
- `goldberg9XXVII_fillsSpace`: 9-XXVII (Koch 9/12-2): the convex hull of the exact corners of the Dirichlet region of the point (1/12, 1/12, 1/4) in its orbit under I-43m (no. 217) (by exact computation, not Lean: 1080-2(10), 19 edges). Matched to Koch's polyhedron of that number (Dissertation, Marburg 1972; Koch and Fischer, Z. Kristallogr. 135 (1972) 73) by Goldberg's formula, number of edges and symmetry; neither the match nor that the hull is the Dirichlet region is a Lean statement; one member.
- `goldberg9XXVIII_fillsSpace`: 9-XXVIII: the half of the stated 9-XXIII by the plane y = 0 through its 2-fold axis; one member (by exact computation, not Lean: 10152-2(10), 19 edges).
- `goldberg9XXIX_fillsSpace`: 9-XXIX: the half of the stated 9-XXIV by the plane 2x + y + 2z = 5/4 through its 2-fold axis; one member (by exact computation, not Lean: 10134-119, 18 edges).
- `further_fillsSpace`: Three further space-fillers, not in Goldberg's table; they may occur in Koch's dissertation (1972), which we have not seen: the half of the stated 9-XXIII by the plane -2y + z = 1/4, the half of the stated 9-XXIV by the plane x - y + z = 1/4, and the convex hull of the exact corners of the Dirichlet region of the point (0, 0, 1/8) in its orbit under I2_13 (no. 199). By exact computation, not Lean: each has nine faces, with 11124-2(10) and 19 edges, 10053-119 and 18 edges, 153-127 and 17 edges.
- `p5Table_length`: Section 5: the table as transcribed has forty-one rows.
- `p5Table_rows`: Section 5: every row of the transcribed table has nine faces, face sides summing to twice the edges, vertices = edges - 7, vertex degrees summing to twice the edges.
- `p5Table_bruckner`: Section 5: every row with a Brueckner number (five in the data) is simple with fourteen vertices.
- `p5Table_formulas`: Section 5 (A), thirty or thirty-one formulas: the transcribed table has 31 different polyhedron formulas.
- `p5Table_formulas_ne_thirty`: Section 5 (A), thirty or thirty-one formulas: the number is not 30, the number in Goldberg's text.
- `p5_control_edges`: Section 5: negative control, a row with one edge more fails the edge sum.

## Further nine-faced space-fillers

The search for Koch's regions (all 36 cubic space groups, orbits of points with coordinates k/24) met eight nine-faced
space-fillers that are not in Goldberg's table; they may occur in Koch's dissertation (1972), which we have not seen.
Three are compared (`further_fillsSpace`, above): two halves of 9-XXIII and 9-XXIV by other planes through the 2-fold axis,
and the region 153-127. Proved but not compared, in the separate library `GoldbergFurther` (modules P5KB to P5KF; not a default target and not imported by `Solution`; `lake build GoldbergFurther` builds it, one module at a time), five more nine-faced Dirichlet regions that are not in Goldberg's table and may occur in Koch's dissertation (1972), which we have not seen: `ennea252_38_fillsSpace` (Pn-3m, no. 224, origin at -43m, point (1/12, 1/3, 1/3); 252-38, 18 edges), `ennea1125_127_fillsSpace` (I432, point (1/24, 7/24, 5/12); 1125-127, 17 edges), `ennea36_143_fillsSpace` (I-43d, no. 220, point (0, 0, 1/8); 36-143, 15 edges), `ennea1026_135_fillsSpace` (I4_132, point (1/24, 5/24, 7/24); 1026-135, 16 edges), `ennea216_135_fillsSpace` (I4_132, point (1/12, 1/3, 1/3); 216-135, 16 edges).
They are kept out of `Challenge.lean` to keep it inside the size limit and to keep the build of `Solution` short.

Not formalised: the other members of 13-I and 13-I-0 and so of 9-XIII to 9-XVI (the cell changes its shape with a and h, so the members are not linear images of one another); that the rebuilt 13-I and 13-I-0 are the solids of Goldberg's two top views (they are fixed only by those drawings: the identification rests on his rows F13 E32 1(10)20-1(20) and F13 E30 850-3(16), his face list for 13-I and his statement that each divides into two congruent parts in two ways; Sections 4.11 and 6 of the paper); the other members of the one-member families; 9-XVII and 9-XVIII for pinwheel fractions other than 1/4, and with parts of different heights (these are not linear images of the stated member; the certificate used here takes rational numbers, one member at a time; 9-XXX is proved for every fraction 0 < f < 1/2 by goldberg9XXXf_fillsSpace); that the half goldberg9XXXf f has nine faces, 17 edges and the formula 1044-46 for 0 < f < 1/2 (exact computation at thirteen fractions, script ninexxx_range.py of the Part V study, with the argument that the sign of each corner of the union against the plane does not change with f and that the union keeps its face structure 66-92 for 0 < f < 1/2); the other points of the positions of 9-XXIV, 9-XXV, 9-XXVI and 9-XXVII and the other cutting planes of 9-XXVIII and 9-XXIX (the region changes its shape with the point, so the members are not linear images of one another; the paper gives the ranges from exact spot checks on grids); that the regions stated for 9-XXIII to 9-XXVII are the polyhedra of Koch's numbers 9/10-1, 9/8-1, 9/8-2, 9/10-2 and 9/12-2 (Koch's coordinates are not available to us: the identification rests on Goldberg's formulas, numbers of edges and stated symmetry, and on the formulas of the two halves); that each stated hull of 9-XXIII to 9-XXVII, 13-I and 13-I-0 is the Dirichlet region of its point (exact Python check, not Lean; the Lean theorems are about the hulls and use the motions of the group only); that each stated solid has nine faces (thirteen for 13-I and 13-I-0, ten for 10-XXIII, eight for 8-XXXIX), and its edge count and face-vertex formula (exact Python checks, not Lean); that the hulls given for 9-XVII, 9-XVIII, 9-XXI, 9-XXI-1 and behind 9-XXII, 9-XXII-1 and 9-XXX are the unions of the pieces of Parts III and IV named in their descriptions, and that the hulls cell13z and trap12V0 are 13-III-0 and 12-V-0 (exact Python checks, not Lean); that the table data p5Table is a faithful transcription of the printed rows (read from the page images); Brueckner's numbers themselves; whether Goldberg's list is complete (open); the identification of each rebuilt solid with Goldberg's drawing (Table 1 and Section 4 of the paper give the reading); that the stated halves are Goldberg's 10-XXIII and 8-XXXIX (they are not in the Part V paper: the identification rests on his description, halves of the eleven-faced cluster 74-74 of four 7-XXVII, two of each hand, by planes through its axis, and on his formulas 10144-48 with 20 edges and 143-36; his drawing of 10-XXIII shows the cluster in other proportions and is not matched by the members we tried, the stated one among them; no drawing of 8-XXXIX was found).

## Checking

`lake build` builds the library, `Challenge` and `Solution`; `python3 scripts/compare_statements.py Challenge.lean
Solution.lean .` checks that the statements and definitions agree word for word; `scripts/verify-comparator.sh` runs
the comparator. Axioms: only `propext`, `Classical.choice`, `Quot.sound`.

No independent human line-by-line audit of the Lean code has been made; the paper has not had human peer review.

Submission, when the author decides: <https://submit.palomar-registry.org/>.

## Credits

Goldberg (1976, 1979, 1981, 1982) for the pieces and constructions. 10-XXIII and 8-XXXIX are from his *On the space-filling decahedra* (Structural Topology 7 (1982) 39–44). The polyhedra 9-XXIII to 9-XXVII are E. Koch's
(*Wirkungsbereichspolyeder und Wirkungsbereichsteilungen zu kubischen Gitterkomplexen*, Dissertation, Marburg 1972; E. Koch and
W. Fischer, Z. Kristallogr. 135 (1972) 73); here each is rebuilt as the convex hull of the exact corners of a Dirichlet region, and their identification with Koch's
numbers rests on Goldberg's formulas, numbers of edges and symmetry. Federico, Brückner and Grace as cited in the paper. Mathlib and the Lean FRO toolchain.

## Licence

Apache-2.0 (code). The paper is CC BY-SA 4.0.
