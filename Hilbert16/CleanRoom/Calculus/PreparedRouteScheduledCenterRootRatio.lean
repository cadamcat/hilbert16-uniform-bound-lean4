import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCentralWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySeparation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.BlockLiteralFactors
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The fitted monomial on the whole ordinary product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


namespace Independent

variable {R} {ρ : ℕ → ℝ} (U : R.Independent ρ)

theorem aligned : U.argument.clock = R.position.index ∘ (U.selected ∘ U.sub ∘ U.prepared.openInput.clock) :=
  congrArg (· ∘ (U.sub ∘ U.prepared.openInput.clock)) U.index

theorem raised_width {μ : FlagExponent R.position.before.m}
    (eq : U.width = raiseExponent U.paired.node μ) :
    U.prepared.width = raiseExponent U.argument.node μ := by
  change raiseExponent U.prepared.openInput.node U.width = _
  refine (congrArg (raiseExponent U.prepared.openInput.node) eq).trans ?_
  simp only [raiseExponent, exponentCoordinates_ofCoordinates]
  erw [extendScaleCoefficient_comp U.paired.node U.prepared.openInput.node U.argument.node
    (fun _ => rfl) (exponentCoordinates R.position.before.m μ)]
  rfl

end Independent

namespace Fit

variable {R} {ν : FlagExponent E.m} {c : ℝ} (U : R.Fit ν c) (O : U.Opening)
  (J : ScheduledCalibratedInput O.retest.result (O.retest.paired.slot (R.paired.slot V.widthSlot))
    (raiseExponent O.retest.paired.node (scheduledWidthExponent U.node ν l)) (fun x => c + x O.axis))
  (ok : E.NoCut) {order target : ℕ} (L : (U.independent O J ok).Lift order target)

/-- The factor on the lower chart is evaluated at the lower
coordinates of the variable input. No agreement between the
free records at the old and corrected hits is required.
Source: `05-elimination.tex:319–337,345–378,765–781`. -/
theorem current_ratio (formation : ScheduledPreparedFormationOn source) (depth : 1 ≤ target) :
    Tendsto (fun x => preparedCenterRoot E.field ν l (L.pair.input x) /
      monomialValue L.result.field L.pair.width x) L.result.sourceFilter (𝓝 1) := by
  let A₀ := U.independent O J ok
  have eq : A₀.width = raiseExponent A₀.paired.node (scheduledWidthExponent U.node ν l) := rfl
  have limit := L.central_ratio formation R.member R.solved R.transverse A₀.aligned
    A₀.prepared.form depth U.positive (A₀.raised_width eq)
  refine limit.congr' ?_
  filter_upwards [(L.pair.maps.tendsto_source L.pair.strict).eventually ok.source_inside] with x hx
  exact congrArg (· / monomialValue L.result.field L.pair.width x) (U.width _ hx)

end Fit

#print axioms Independent.aligned
#print axioms Independent.raised_width
#print axioms Fit.current_ratio

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
