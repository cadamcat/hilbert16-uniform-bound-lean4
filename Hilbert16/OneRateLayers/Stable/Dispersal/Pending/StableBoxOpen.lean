import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerBoxOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The complex box of bounded stable arguments is open

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The complex box of bounded stable arguments is open. -/
theorem isOpen_stableBoundedBox (S : StableSpec) (b c : ℝ) : IsOpen (stableBoundedBox S b c) := by
  have hState : Continuous fun w : StableBoundedPoint S => w.1 := continuous_fst
  have hParameters : Continuous fun w : StableBoundedPoint S =>
      w.2 - complexify S.parameterCenter :=
    continuous_snd.sub continuous_const
  unfold stableBoundedBox
  exact (isOpen_lt (continuous_norm.comp hState) continuous_const).inter
    (isOpen_lt (continuous_norm.comp hParameters) continuous_const)

end Hilbert16.OneRateLayers
