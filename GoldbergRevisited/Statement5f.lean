module

public import GoldbergRevisited.Statement
meta import Lean.Meta.Tactic.AuxLemma
meta import Lean.Elab.Command

@[expose] public section

/-!
# Goldberg Revisited, Part V (version 3): the definitions of the statements for 9-XXX at every pinwheel fraction

The second namespace `GoldbergRevisited.Enneahedra` block of `Challenge.lean`, copied word for word (in `Challenge.lean` it follows
the stretch of `GoldbergRevisited/Statement.lean`). It is kept in its own module so that `Statement.lean`, and with it every
module of the library, stays as in version 2. The definitions contain no proofs and no pattern matches.

**The auxiliary constants.** For numerals Lean adds auxiliary theorems (`_proof_k`, such as `(1 + 1).AtLeastTwo`) and, within
one module, reuses the first one of each statement. In `Challenge.lean` the two definitions below therefore use the auxiliary
theorems already made for the definitions before them, which are constants of `Statement.lean` (the same stretch, word for word).
Lean's cache of auxiliary theorems is not stored in `.olean` files, so the command below fills it, before the definitions, with
the auxiliary theorems of `Statement.lean` outside the namespace `Heptahedra` (the part that `Challenge.lean` carries). The
definitions then elaborate to the same terms as in `Challenge.lean`, constant for constant, which the comparator requires. The
command adds no declaration and no axiom; it only changes which existing theorem the elaborator picks.
-/

open Lean Meta Elab Command in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `GoldbergRevisited.Statement | throwError "GoldbergRevisited.Statement is not imported"
  for n in env.header.moduleData[idx.toNat]!.constNames do
    let last := match n with | .str _ s => s | _ => ""
    if last.startsWith "_proof_" && !(`GoldbergRevisited.Heptahedra).isPrefixOf n then
      if let some t := env.find? n then
        if t.levelParams.isEmpty then
          let key : AuxLemmaKey := { type := t.type, isPrivate := false, defeq := false }
          modifyEnv fun e => auxLemmasExt.modifyState e fun s =>
            if s.lemmas.contains key then s else { s with lemmas := s.lemmas.insert key (n, []) }

namespace GoldbergRevisited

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

end GoldbergRevisited
