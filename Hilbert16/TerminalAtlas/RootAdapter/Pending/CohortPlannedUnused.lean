import Hilbert16.Blueprint.Controls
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
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RestrictedPlanUnused
/-! # Unused seams for responses of a selected chart cohort

The selected packet's plan is the actual restricted plan. Its planned
response therefore inherits the unused comparison on that plan for
any admitted seed.
Source: `04-calculus.tex:95–109,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.CleanRoom.Refinement
open Hilbert16.OneRateLayers.PathSupply

variable {a m m₀ n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C} {V : Set (Space k)}

private theorem plannedEval_unused (X : ChartDispersal A word array E)
    (S : X.toFlagRawJet.ChartShrink E') (node : Fin m₀ ↪o Fin m)
    (unused : ∀ (R : PacketRequest m n k b) {T : PacketTest F n b (X.plan R).working}
      (Ev : PacketEvaluation X.core T), Unused node Ev)
    {Z : PacketCore (FlagLift F) F n b} (D : PacketData Z)
    (core : Z = S.jet.toCore X.nodes_pos) (plan : HEq D.plan (X.restrictPlan S))
    (R : PacketRequest m n k b) {T : PacketTest F n b (D.plan R).working}
    (Ev : PacketEvaluation Z T) : Unused node Ev := by
  subst Z
  have applied : ∀ {U : PacketTest F n b (X.restrictPlan S R).working}
      (e : PacketEvaluation (S.jet.toCore X.nodes_pos) U), Unused node e :=
    fun {_} e => X.unused_of_restrictPlan S node unused R e
  rw [← eq_of_heq plan] at applied
  exact applied Ev

private theorem history_request_exists (Y : ChartDispersal A word array E')
    (W : PacketRegimeWitness Y.core) {Z : PacketCore (FlagLift F) F n b} (D : PacketData Z)
    (core : Z = Y.core) (data : HEq D (ChartDispersal.suppliedFreePacketDataOf Y W)) :
    ∀ h : D.availability.History, ∃ R, (D.availability.state h).request = (D.plan R).working := by
  subst Z
  obtain rfl := eq_of_heq data
  obtain ⟨plan, _, _, _, -, states⟩ := ChartDispersal.suppliedFreePacketDataOf_chartMetadata Y W
  intro h
  obtain ⟨_, _, R, request⟩ := states h
  exact ⟨R, request.trans (congrArg (fun p => (p R).working) plan).symm⟩

/-- Every state of the selected cohort still uses a working request of
its restricted plan, including after a later finite demand. -/
theorem ChartFrameCohortPlanTrace.history_unused {X : ChartDispersal A word array E}
    {Q : ChartFramePacket A word E' V} (trace : ChartFrameCohortPlanTrace X Q)
    (node : Fin m₀ ↪o Fin m)
    (unused : ∀ (R : PacketRequest m n k b) {T : PacketTest F n b (X.plan R).working}
      (Ev : PacketEvaluation X.core T), Unused node Ev)
    (h : Q.data.availability.History) : Unused node ((Q.data.availability.state h).evaluation ()) := by
  obtain ⟨Y, _, _, _, _, W, core, data⟩ := trace.selectedDatum
  obtain ⟨R, request⟩ := history_request_exists Y W Q.data core data h
  have onPlan : ∀ {T : PacketTest F n b (Q.data.plan R).working}
      (Ev : PacketEvaluation Q.core T), Unused node Ev :=
    fun {_} Ev => plannedEval_unused X trace.shrink node unused Q.data trace.core trace.plan R Ev
  rw [← request] at onPlan
  exact onPlan ((Q.data.availability.state h).evaluation ())

#print axioms ChartFrameCohortPlanTrace.history_unused

end Hilbert16.RawPackets
