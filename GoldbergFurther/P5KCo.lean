module

public import GoldbergFurther.P5KCn

@[expose] public section

/-!
# The further nine-faced space-filler 1125-127, a Dirichlet region of the group I432, fills space (part 15)

Part 15 of the separation check of `p5kcCert` (module `P5KC`): copies 5 to 6.
-/

namespace GoldbergRevisited

open Set

section P5KCo


theorem p5kcCert_tet5 : p5kcCert.tetRow ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c6_0 : p5kcCert.sepCell ⟨6, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c6_1 : p5kcCert.sepCell ⟨6, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c6_2 : p5kcCert.sepCell ⟨6, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c6_3 : p5kcCert.sepCell ⟨6, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c6_4 : p5kcCert.sepCell ⟨6, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c6_5 : p5kcCert.sepCell ⟨6, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c6_6 : p5kcCert.sepCell ⟨6, by decide⟩ ⟨6, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c6_7 : p5kcCert.sepCell ⟨6, by decide⟩ ⟨7, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c6_8 : p5kcCert.sepCell ⟨6, by decide⟩ ⟨8, by decide⟩ = true := by decide +kernel

theorem p5kcCert_c6_9 : p5kcCert.sepCell ⟨6, by decide⟩ ⟨9, by decide⟩ = true := by decide +kernel

end P5KCo

end GoldbergRevisited
