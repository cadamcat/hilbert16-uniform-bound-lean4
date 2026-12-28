import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CohortPlannedUnused
/-! # Unused seams on a fitted chart datum

An unchanged working plan retains the unused comparisons on each reply.
Each fitted state also inherits the comparison of its original chart state.
Source: `04-calculus.tex:95–109,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.CleanRoom.Refinement
open Hilbert16.OneRateLayers.PathSupply
open private plannedEval_unused from Hilbert16.TerminalAtlas.RootAdapter.Pending.CohortPlannedUnused

variable {a m m₀ n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C} {V : Set (Space k)}

/-- Unused comparisons persist on fitted histories and every reply of
the retained working plan. -/
theorem ChartFrameCohortPlanTrace.unused_on_fitted_datum {X : ChartDispersal A word array E}
    {Q : ChartFramePacket A word E' V} (trace : ChartFrameCohortPlanTrace X Q)
    (node : Fin m₀ ↪o Fin m)
    (unused : ∀ (R : PacketRequest m n k b) {T : PacketTest F n b (X.plan R).working}
      (Ev : PacketEvaluation X.core T), Unused node Ev)
    (datum : PacketData Q.core) (samePlan : datum.plan = Q.data.plan)
    (available : ∀ h : datum.availability.History, ∃ h' : Q.data.availability.History,
      Q.data.availability.state h' = datum.availability.state h) :
    (∀ h : datum.availability.History, Unused node ((datum.availability.state h).evaluation ())) ∧
      ∀ (R : PacketRequest m n k b) (ι : Type)
        (T : ControlledPacketTests F b (datum.plan R).working ι)
        (covers : T.Covers (datum.plan R).comparisons) (rooms : datum.familyRooms R ι T)
        (seed : ∀ i, PacketFlagEvaluation Q.core (T.test i)) (i : ι),
        Unused node ((datum.planned_response R ι T covers rooms seed).evaluation i) := by
  constructor
  · intro h
    obtain ⟨h', same⟩ := available h
    rw [← same]
    exact trace.history_unused node unused h'
  · intro R ι T covers rooms seed i
    exact plannedEval_unused X trace.shrink node unused datum trace.core
      ((heq_of_eq samePlan).trans trace.plan) R
      ((datum.planned_response R ι T covers rooms seed).evaluation i)

#print axioms ChartFrameCohortPlanTrace.unused_on_fitted_datum

end Hilbert16.RawPackets
