import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularNativeMarkedData
import Hilbert16.CleanRoom.Calculus.AngularScheduledMarkedAssembly
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartCarriedPlans
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Negative-prefix values for the prepared calculus

The selected native schedules give the estimate at the original marked
points. The rate and angle are chosen after the finite derivative request
and the cutoff precision floor.
Source: 03-separation.tex:1053–1115,1211–1255,1335–1354;
04-calculus.tex:407–432,494–537.
-/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.Route

/-- The selected marked member has the finite negative-prefix estimate. -/
theorem preparedNegativePrefixValues_proof : PreparedNegativePrefixValues := by
  intro Tag m n k F b C K V D S hm marked
  obtain ⟨_, _, _, _, _, _, _, native⟩ := marked
  exact negativeRateBelowLastAfter_of_markedNativeSchedules hm (native hm)

#print axioms preparedNegativePrefixValues_proof

end Hilbert16.CleanRoom.Route
