import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
/-! # The restriction of a frame to itself

Every core restricts itself, and a served chart restricted along this restriction is the chart itself.
Source: `04-calculus.tex:36–77,223–241,623–652`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every core restricts itself. -/
def PacketRestriction.refl (C : PacketCore Tag F n b) : PacketRestriction C C where
  backgroundAtlas := rfl
  background := rfl
  logarithm := rfl
  lift := rfl
  real_subset := Subset.rfl
  cofinal := fun R => ⟨R, R.refines_refl, fun T => Filter.Eventually.of_forall fun q => T.point_admissible q⟩

end Hilbert16.CleanRoom
