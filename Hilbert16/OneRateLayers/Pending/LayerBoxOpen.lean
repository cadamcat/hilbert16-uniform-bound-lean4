import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
/-!
# The complex box of bounded layer arguments is open
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Intersection of four preimages of open balls under the continuous projections `w ↦ w.1`, `w.2.1`, `w.2.2.1`, `w.2.2.2` (`isOpen_lt` with `continuous_norm.comp`). -/
/-- The complex box of bounded layer arguments is open. -/
theorem isOpen_layerBoundedBox (S : LayerSpec) (a b c : ℝ) : IsOpen (layerBoundedBox S a b c) := by
  have hLeft : Continuous fun w : LayerBoundedPoint S => w.1 := continuous_fst
  have hRight : Continuous fun w : LayerBoundedPoint S => w.2.1 :=
    continuous_fst.comp continuous_snd
  have hState : Continuous fun w : LayerBoundedPoint S =>
      w.2.2.1 - (S.base.stateCenter : ℂ) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const
  have hParameters : Continuous fun w : LayerBoundedPoint S =>
      w.2.2.2 - complexify S.base.parameterCenter :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const
  unfold layerBoundedBox
  exact
    (isOpen_lt (continuous_norm.comp hLeft) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hRight) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp hState) continuous_const).inter
          (isOpen_lt (continuous_norm.comp hParameters) continuous_const)))

end Hilbert16.OneRateLayers
