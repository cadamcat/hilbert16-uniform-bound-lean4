import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# The amplitude room of the continued fast-damping passage

The continued passage through the leading band is a Picard contraction on a
fixed state disk once the layer amplitudes are reduced once: the field vanishes
when every (fast) layer vanishes, so its size and its state-Lipschitz constant
are bounded by the layer size divided by the profile radius, and along the
integration paths the layer profiles have integrated size at most a fixed
multiple of the amplitude divided by the fast lower rate. The reduction depends
only on the numerical room data.
Source: `08-mixed.tex:3–65,261–305`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The amplitude room of the continued fast-damping passage: a fixed fraction of the profile radius, reduced
by the state radius times the fast lower rate over the field bound and the number of layers.
Source: `08-mixed.tex:261–305`. -/
def mixedFastPassageAmplitude (D : MixedRoomData) : ℝ :=
  min D.profileRadius (D.stateRadius * D.profileRadius * D.fastLower /
    ((|D.fieldBound| + 1) * ((D.left.count + D.right.count : ℕ) + 1))) / 65536

theorem mixedFastPassageAmplitude_pos (S : MixedSpec) : 0 < mixedFastPassageAmplitude (mixedRoomData S) := by
  have h1 := S.profileRadius_positive
  have h2 := S.stateRadius_positive
  have h3 := S.fastLower_positive
  unfold mixedFastPassageAmplitude
  simp only [mixedRoomData]
  apply div_pos _ (by norm_num)
  apply lt_min h1
  positivity

theorem mixedFastPassageAmplitude_le (S : MixedSpec) :
    mixedFastPassageAmplitude (mixedRoomData S) ≤ S.profileRadius / 65536 := by
  unfold mixedFastPassageAmplitude
  simp only [mixedRoomData]
  exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)

end Hilbert16.MixedLayers
