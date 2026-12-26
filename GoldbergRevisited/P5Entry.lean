module

public import GoldbergRevisited.Statement5
public import GoldbergRevisited.P5Ennea
public import GoldbergRevisited.P5VIII
public import GoldbergRevisited.P5IX
public import GoldbergRevisited.P5IXz
public import GoldbergRevisited.P5Trap12z
public import GoldbergRevisited.P5XIX
public import GoldbergRevisited.P5Join
public import GoldbergRevisited.P5Tri17
public import GoldbergRevisited.P5Tri18
public import GoldbergRevisited.P5Tri30
public import GoldbergRevisited.P5K23b
public import GoldbergRevisited.P5K24b
public import GoldbergRevisited.P5K25g
public import GoldbergRevisited.P5K26b
public import GoldbergRevisited.P5K27j
public import GoldbergRevisited.P5KAf
public import GoldbergRevisited.P5C13b
public import GoldbergRevisited.P5C130b
public import GoldbergRevisited.P5Stretch  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg Revisited, Part V: the maps of the statements

The library's rhombic map `p5E` (a linear equivalence, `P5Ennea.lean`) is the function `Enneahedra.planarMap` of the statements.
-/

namespace GoldbergRevisited

theorem p5E_image {p q : ℝ} (h : p * q - (-p) * q ≠ 0) (S : Set Space) :
    (p5E h : Space → Space) '' S = Enneahedra.planarMap p q '' S := by
  congr 1; funext z; rw [p5E_apply]; rfl

end GoldbergRevisited
