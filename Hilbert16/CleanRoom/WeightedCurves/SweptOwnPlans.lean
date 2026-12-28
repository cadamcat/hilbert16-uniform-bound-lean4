import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.WeightedCurves.SweepPlanRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # Fitted plans of a member with native column sweeps

The member's finite requests fix their sweeps before the carried family
is read. Each good window gives a safe column on that family at the
actual fitted plan.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:95–127,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- One member with its fitted requests and native column estimates. The
window used for the estimates is a third of the original safe interval. -/
structure SweptOwnPlans (V : ServedChart C) (Z : FrameAtom C) (g : PacketRequest m n k b → ℝ)
    extends OwnPlanRequests Z where
  good : PacketRequest m n k b → GoodSweeps V.chart
  good_fits : ∀ R, box ⊆ (good R).sweeps.near
  good_orders : ∀ R, (good R).sweeps.order ≤ (plan R).jetOrder ∧ (good R).sweeps.order ≤ (plan R).taylorOrder
  reply : ∀ (R O J : PacketRequest m n k b) (closed : ClosedDemands Z.core J),
    J = (plan R).lowerAngles O.maximumJoinEpsilon O.maximumJoinEpsilon_positive →
    LaterRequestExtension J (O.withItems J) → FitsAll Z.core O.ordinary J → closure O.ordinary.larger ⊆ box →
    ∀ {u : ℕ} {ι : Type} (A : ControlledPacketTests F b O ι), A.InAngularRooms → V.carrier.Carries A →
    CommonFar A A.threshold →
    ∀ seed : ∀ (e : Fin (u + 1)) i, PacketFlagEvaluation Z.core ((A.withItems J).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ, 0 < δ →
    ∃ (E : ∀ i, PacketEvaluation Z.core ((A.withItems J).test i))
      (D : DifferentiatedPacketBounds (A.withItems J) E),
      (∀ e i, (E i).lift = (seed e i).lift) ∧
      (∀ e i c word z, z ∈ (E i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
        ((E i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z) ∧
      (∀ t ht, (D.transition t ht).truncation = (closed.cuts (O := O)).truncation t ht) ∧
      (∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        (closed.cuts (O := O)).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ Q, Q.Refines (O.withItems J) → PacketLabelGrowth (A.withItems J) E Q (g Q)) ∧
      (∀ d ∈ D.threshold.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (A.withItems J) D ∧
      ∀ i (x : ℝ), (A.test i).geometry.commonStart < x → D.threshold.Ready (A.test i).path x →
        GoodWindows (A.test i) O.collarWindowConstant
          (Icc (x - O.safeIntervalLength / 3) (x + O.safeIntervalLength / 3))
          (packetRealSourcePath (A.test i)) ((good R).sets δ) x →
        SafeColumn (E i) D.threshold D.constant x

end Hilbert16.CleanRoom.JointGrowth
