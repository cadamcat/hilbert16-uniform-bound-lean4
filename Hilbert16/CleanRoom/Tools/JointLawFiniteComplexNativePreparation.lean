import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendMonomial
import Hilbert16.CleanRoom.Tools.JointLawCutoffCoverage
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexInputPreparation
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawFiniteNativeReady
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.InterpolationReady
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedOutput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.Readiness
/-! # The finite complex input before a selected native continuation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b}

/-- The selected datum's own plans already provide a finite ready
baseline for each output request. Its enlargements preserve all the
positive jet, angular, comparison and ordinary controls of that plan.
Source: 03-separation.tex:91–112,142–172;
04-calculus.tex:34–77,223–241,695–713. -/
def finiteComplexInputPreparation (data : PacketData Out) :
    FiniteComplexInputPreparation data (fun _ _ => True) :=
  FiniteComplexInputPreparation.choose fun R => by
    obtain ⟨Q, h⟩ := plannedComplexRetargetingReady_exists data R
    obtain ⟨refines, joins, buffers, safe, collar, _⟩ := h.1.1.1
    refine ⟨Q, ⟨refines, buffers, safe, collar⟩, joins, ?_⟩
    intro W paid retained
    exact ⟨plannedComplexRetargetingReady_enlarge data R Q W h paid.refines
      (retained.trans joins.symm) paid.buffers paid.safe paid.collar, trivial⟩

#print axioms finiteComplexInputPreparation
end Hilbert16.CleanRoom.JointGrowth
