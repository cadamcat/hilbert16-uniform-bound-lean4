import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The restriction of a frame to itself

Every core restricts itself, and a served chart restricted along this restriction is the chart itself.
Source: `04-calculus.tex:36–77,223–241,623–652`. -/

set_option autoImplicit false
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

/-- A served chart restricted to its own frame is the chart itself. -/
theorem ServedChart.restrict_refl {C : PacketCore Tag F n b} (V : ServedChart C) :
    V.restrict (PacketRestriction.refl C) = V :=
  rfl

#print axioms PacketRestriction.refl
#print axioms ServedChart.restrict_refl

end Hilbert16.CleanRoom
