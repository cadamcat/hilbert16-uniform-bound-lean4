import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OneScaleClockTransfer
import Hilbert16.Blueprint.FlagCalculus.OneScaleSelectedStates
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.SourceClockFreeRules
import Hilbert16.Blueprint.Systems
/-!
# Free continuation rules of one-scale selected states

A one-scale selected state lies on the entire source clock, which follows the
free continuation rules. Source: 02-flags.tex:288–294; 04-calculus.tex:663–694.
-/

noncomputable section

namespace Hilbert16.Blueprint

/-- The controlled test of a one-scale selected state follows the free
continuation rules. -/
theorem OneScaleSelectedState.followsFreeRules
    {C : PacketCore Unit singleFreeSignature 1 (0 : Space 1)} (H : OneScaleSelectedState C) :
    FollowsFreeRules (H.controlled.test ()).path := by
  rw [H.controlled_test (), H.clock]
  exact followsFreeRules_sourceFreePath _ _ _

end Hilbert16.Blueprint
