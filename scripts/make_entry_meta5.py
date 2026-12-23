"""Part V (23 Dec 2026): write formalization.yaml, CLAIMS.md and README.md of goldberg-revisited-part5-lean from comparator.json
(run make_entry5.py first, in the entry directory). Structure as Part IV's make_entry_meta.py. With Claude (Anthropic)."""
import json
T = json.load(open('comparator.json'))['theorem_names']
short = [t.split('.')[-1] for t in T]
ONE = "as rebuilt, one member"
NOTE = {
 'goldberg9I1_fillsSpace': "9-I-1: the arm of the deformed seven-cube star (Part III's capped prism, box height 2), " + ONE + ".",
 'goldberg9I2_fillsSpace': "9-I-2: the arm of the thirteen-cube star (box height 4), " + ONE + ".",
 'goldberg9I3_fillsSpace': "9-I-3: the arm of the four-cube star (box height 1), " + ONE + ".",
 'goldberg9II_fillsSpace': "9-II: the half z <= 0 of the pencil cube stretched by every lam > 0 along (1, 1, 1).",
 'goldberg9II0_fillsSpace': "9-II-0: the half of the pencil cube by the plane through two opposite corners, stretched by every lam > 0 along (1, 1, 1).",
 'goldberg9III_fillsSpace': "9-III: the half of every right or inclined symmetric hexagonal prism (w, b, c, L > 0, every shear dx) by a central plane cutting both bases.",
 'goldberg9IV_fillsSpace': "9-IV: the quarter of the truncated octahedron by the planes y = z and y = -z, " + ONE + ".",
 'goldberg9V_fillsSpace': "9-V: the quarter of the truncated octahedron by the planes z = 0 and x = 3y, " + ONE + ".",
 'goldberg9VI_fillsSpace': "9-VI: the quarter of 16-I nearest one hexagon, " + ONE + ".",
 'goldberg9VII_fillsSpace': "9-VII: the half of the ten-of-diamonds by the plane x = 3y through its axis, " + ONE + ".",
 'goldberg9VIII_fillsSpace': "9-VIII: the third of 16-I by half-planes from its 3-fold axis, " + ONE + ".",
 'goldberg9IX_fillsSpace': "9-IX: the third of 13-III by half-planes from its 3-fold axis (triangular frame), " + ONE + ".",
 'goldberg9IX0_fillsSpace': "9-IX-0: the third of 13-III-0 (triangular frame), " + ONE + ".",
 'goldberg9X_fillsSpace': "9-X and 9-X-2: the half z <= 0 of the rectangular cell 12-II, every a, b, u, w > 0, L >= 0 (L = 0: 9-X-2).",
 'goldberg9X1_fillsSpace': "9-X-1: the half of 12-II by a plane through its axis x, every a, b, u, w > 0, L >= 0.",
 'goldberg9XI0_fillsSpace': "9-XI-0: the half z <= 0 of the trapezoidal cell 12-V-0 (its tiling by congruent layers built here), " + ONE + ".",
 'goldberg9XI1_fillsSpace': "9-XI-1: the half z <= 0 of the trapezoidal cell 12-V, " + ONE + ".",
 'goldberg9XI2_fillsSpace': "9-XI-2: the half of 12-V by the plane 4x = 3z through its 2-fold axis, " + ONE + ".",
 'goldberg9XII_fillsSpace': "9-XII and 9-XII-0: the half y <= 0 of the rhombic cell 12-III, every u > 0, L >= 0, p, q != 0 (L = 0: 9-XII-0).",
 'goldberg9XIX_fillsSpace': "9-XIX: the half of the ten-faced third of the truncated octahedron by the plane x + y = z, " + ONE + ".",
 'goldberg9XX_fillsSpace': "9-XX: the half of the eleven-faced half of 16-I by the plane y = -3z, " + ONE + ".",
 'goldberg9XXI_fillsSpace': "9-XXI: the join of the eighth pin (1/4) 0 (7-XXVII) with its mirror image, " + ONE + ".",
 'goldberg9XXI1_fillsSpace': "9-XXI-1: the join of the eighth pin (1/4) (1/2) (7-XXVII-1) with its mirror image, " + ONE + ".",
 'goldberg9XXII_fillsSpace': "9-XXII: the half of the eleven-faced union of four 7-XXVII by the plane 2x - z = 3, " + ONE + ".",
 'goldberg9XXII1_fillsSpace': "9-XXII-1: the half of the eleven-faced union of four 7-XXVII-1 by the plane x/2 - 3z = 5, " + ONE + ".",
 'p5Table_length': "Section 5: the table as transcribed has forty-one rows.",
 'p5Table_rows': "Section 5: every row has nine faces, face sides summing to twice the edges, vertices = edges - 7, vertex degrees summing to twice the edges.",
 'p5Table_bruckner': "Section 5: the five rows with a Brueckner number are simple with fourteen vertices.",
 'p5Table_formulas': "Section 5, disagreement 2: the table has 31 different polyhedron formulas.",
 'p5Table_formulas_ne_thirty': "Section 5, disagreement 2: not 30, as Goldberg's text says.",
 'p5_control_edges': "Section 5: negative control, a row with one edge more fails the edge sum.",
}
for s in short: assert s in NOTE, s
FILL = [s for s in short if s.endswith('_fillsSpace')]; FACT = [s for s in short if not s.endswith('_fillsSpace')]
PARAM = ['goldberg9II_fillsSpace', 'goldberg9II0_fillsSpace', 'goldberg9III_fillsSpace', 'goldberg9X_fillsSpace', 'goldberg9X1_fillsSpace', 'goldberg9XII_fillsSpace']
NOT = ("9-XIII to 9-XVI (the parents 13-I and 13-I-0 not rebuilt); 9-XXIII to 9-XXIX (Koch's Dirichlet regions, no coordinates); "
       "9-XVII, 9-XVIII and 9-XXX (rebuilt and shown to fill space in exact computation, Section 4.9 of the paper; their pieces "
       "need motions by 120-degree turns, and the library's tiling certificate takes rational orthogonal motions only); the other "
       "members of the one-member families; the edge counts and face-vertex formulas of the rebuilt solids (exact Python checks, not "
       "Lean); Brueckner's numbers themselves; whether Goldberg's list is complete (open); the identification of each rebuilt "
       "solid with Goldberg's drawing (Table 1 and Section 4 of the paper give the reading).")
def wrap(t, ind):
    out, line = [], ''
    for w in t.split():
        if len(line) + len(w) + 1 > 70: out.append(line); line = w
        else: line = (line + ' ' + w).strip()
    out.append(line); return '\n'.join(ind + l for l in out)
I6 = ' ' * 6
al = '\n'.join(f'''    - source: "Part V {'Theorem 1' if s in FILL else 'Section 5'}, {NOTE[s].split(':')[0]}"
      lean: "GoldbergRevisited.Enneahedra.{s}"
      module: "Challenge"
      status: "proved"
      note: "{NOTE[s].replace('"', "'")}"''' for s in short)
y = f'''# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json
# formalization.yaml v0.4
version: "v0.4"

project:
  name: "Goldberg's space-filling enneahedra: twenty-five symbols of his 1982 table fill space, and the table's arithmetic"
  description: >-
{wrap("Michael Goldberg's table of the known convex space-filling enneahedra (1982) lists forty-one symbols, 9-I-1 to 9-XXX. "
      "Thirty are rebuilt exactly in DICTO's Part V paper; for twenty-five of them the rebuilt solid is proved to fill Euclidean "
      "3-space in the strict sense of Parts I to IV: a compact convex body with non-empty interior, and countably many isometric "
      "copies cover space, have pairwise disjoint interiors and are locally finite. Families are proved for every member where "
      "the construction has free parameters and the proof covers them; one member elsewhere. The arithmetic of all forty-one "
      "printed rows is decided by the kernel, with the count of different formulas (31, not 30 as the text says). The definitions "
      "and library of DICTO's Part I to Part IV entries are carried over unchanged. This formalises Theorem 1 of DICTO's Part V "
      "paper (draft, 23 December 2026) for those twenty-five symbols, and its Section 5 table facts.", '    ')}
  authors:
    - "DICTO"
  license: "Apache-2.0"
  responsible_maintainers:
    - "DICTO"

classification:
  arxiv: ["math.MG"]
  msc2020: ["52C22", "52B10"]

sources:
  - title: "Goldberg's Space-Fillers Revisited: Knowns and Unknowns. Part V: The Enneahedra (draft, 23 December 2026; Theorem 1, Section 5)"
    authors:
      - "DICTO"
    type: "paper"
    location: "draft, not yet published"
    relationship: "formalizes"
    note: >-
{wrap("Theorem 1 for twenty-five of the thirty rebuilt symbols, and the table facts of Section 5, as stated in the theorems below. Not formalised: " + NOT, I6)}
    license: "CC-BY-SA-4.0"
    author_endorsement: "participated"
  - title: "On the space-filling enneahedra"
    authors:
      - "M. Goldberg"
    id: "doi:10.1007/BF00147314"
    type: "paper"
    location: "Geom. Dedicata 12 (1982) 297-306"
    relationship: "formalizes"
    note: >-
{wrap("Goldberg's table of the space-filling enneahedra and his constructions, from which he concludes that each piece fills space. They supply the pieces and the route of each proof; the printed edges and formulas are transcribed into the table data p5Table.", I6)}
    author_endorsement: "n/a"
  - title: "Goldberg's Space-Fillers Revisited: Knowns and Unknowns. Part III: The Heptahedra (paper #135)"
    authors:
      - "DICTO"
    id: "doi:10.5281/zenodo.25150971"
    type: "paper"
    location: "https://doi.org/10.5281/zenodo.25150971"
    relationship: "background"
    note: "Part III and its library (with Parts I, II and IV), used here unchanged; the arms of 9-I and the pinwheel pieces are Part III's."
    license: "CC-BY-SA-4.0"
    author_endorsement: "participated"

related_formalizations:
  - id: "PALOMAR-2026-12-06-000062"
    relationship: "other"
    note: "DICTO's Part I entry (goldberg-revisited-lean): its definitions are carried in the same definitions block."

status:
  scope: >-
{wrap("Formalised: FillsSpace for twenty-five rebuilt symbols of Goldberg's 1982 table, as stated (" + ', '.join(FILL) + "), and the table facts (" + ', '.join(FACT) + "). Not formalised: " + NOT, '    ')}
  sorry_count: 0
  sorry_in_definitions: 0
  axioms: []

automation:
  methods:
    - method: "agent"
      models: ["Claude Opus (Anthropic)"]
      framework: "Claude Code (Opus)"
      tool_setup: >-
{wrap("A Claude Code agent wrote the Lean statements and proofs in a terminal session, compiling with Lake against Mathlib v4.35.0-rc2 on a Linux workstation; tiling certificates generated by Python scripts from the exact study data and checked in Lean; plain Mathlib tactics otherwise.", " " * 8)}
      cost:
        wall_time: "23 December 2026"
        spend_usd: "subscription-based"
        hardware: "local Linux workstation"
      prompting_notes: >-
{wrap("DICTO set the project, the strict definition of filling space and the order of the series; the agent followed Goldberg's constructions symbol by symbol, with milestone builds and negative controls.", " " * 8)}
  spend_usd: "subscription-based"
  notes: >-
{wrap("DICTO directed the work; the Lean statements and proofs were written by the agent. Every milestone was checked by a Lake build and by #print axioms (only propext, Classical.choice and Quot.sound). No independent human line-by-line audit of the Lean code has been made.", '    ')}

fidelity:
  divergences: >-
{wrap("(1) Each symbol is given by explicit corners or cutting planes, as one realization of its family or as a parameterized family; different parameter values can give similar pieces. (2) One-member symbols cover only the member stated. (3) 9-IX and 9-IX-0 are given in the triangular frame (u, v, z) -> (u + v/2, sqrt 3/2 v, z); 9-XII through the linear map (x, y) -> (p(x - y), q(x + y)). (4) FillsSpace allows any isometries, reflections included. (5) Some theorems hold on a larger set than the enneahedral members (every L >= 0, every lam > 0); the extra members are other convex solids or the -0 members. (6) The table data p5Table is a transcription of the printed rows (edges, face counts, vertex counts, Brueckner flag), not a computation from solids.", '    ')}

review:
  status: "self-assessed"
  reviewers:
    - "none"
  notes: >-
    The statement file was compared with the Part V paper (Table 1). The
    paper has not had human peer review.

alignment:
  namespace: "GoldbergRevisited.Enneahedra"
  statements:
{al}

acknowledgements: >-
{wrap("Mathlib and the Lean FRO toolchain; the Palomar template. Mathematical credits as listed under sources and as cited in the paper: Goldberg (1976, 1979, 1981, 1982); Federico; Brueckner; Grace; Koch.", '  ')}
'''
open('formalization.yaml', 'w').write(y)
c = f'''# Claims and the theorems that prove them

Each line: claim :: kind :: checked theorems :: why the theorems prove the claim itself and not only instances of it.
`FillsSpace P` (Part I's definition, unchanged): `P` is compact and convex with non-empty interior, and countably many
isometric copies cover space, have pairwise disjoint interiors and are locally finite.

- Theorem 1, the symbols whose constructions have free parameters fill space for every member in the hypotheses :: construction :: {', '.join(PARAM)} :: quantified over every parameter value in the hypotheses
- Theorem 1, twenty-five rebuilt symbols fill space; the others among them one member each, as rebuilt :: construction :: {', '.join(s for s in FILL if s not in PARAM)} :: the stated member is the rebuilt solid itself (Section 4 of the paper)
- Section 5, the arithmetic of the forty-one printed rows and the count of formulas :: table fact :: {', '.join(FACT)} :: decided by the kernel over the whole transcribed table; the control fails as it must

Not formalised (one list, the same in README and formalization.yaml): {NOT}
'''
open('CLAIMS.md', 'w').write(c)
lst = '\n'.join(f'- `{s}`: {NOTE[s]}' for s in short)
r = f'''# Goldberg's Space-Filling Enneahedra in Lean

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

{len(short)} theorems in `Challenge.lean` (statements, `sorry`) and `Solution.lean` (proofs from the library):

{lst}

Not formalised: {NOT}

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
'''
open('README.md', 'w').write(r)
print('written formalization.yaml, CLAIMS.md, README.md;', len(short), 'theorems')
