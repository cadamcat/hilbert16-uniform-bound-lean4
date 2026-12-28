import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRetained
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCalibrated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDirect
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFactor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFreshRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInventory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # An independent substitution at a calibrated center -/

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

/-- Data fixed before choosing the accuracy of a thickness lift
or a new promotion. The numerical width is on the lower clock.
The independent chart uses its own monomial evaluated at the target
physical inputs and the preassigned reference records.
Source: `05-elimination.tex:233–245,333–400,750–767,818–834`. -/
structure Independent (R : V.Past E) (ρ : ℕ → ℝ) where
  selected : ℕ → ℕ
  strict : StrictMono selected
  change : R.position.before.Correction
  index : change.index = R.position.index ∘ selected
  clock : change.result.chain.index = E.chain.index ∘ selected
  reference : ℕ → Space (R.position.before.n + R.position.before.k)
  points : ∀ a, change.result.anchors.point a = reference (selected a)
  projected : ∀ a, R.paired.project (reference a) = V.ambient.endpoint.anchors.point (R.clock a)
  discrepancy : ∀ᶠ a in atTop, 0 < ρ a ∧ dist (R.target a) (reference a) ≤ 1/2 * ρ a
  input : ScheduledPreparedEndpoint source
  paired : ScheduledPreparedRetention change.result input
  sub : ℕ → ℕ
  compare : Fin (R.position.before.d+1) → Prop
  same : paired.SameStage sub compare
  pass : paired.Passive
  chronological : paired.Chronological sub (fun _ _ g => g.LeadingComparison)
  samples : paired.ExactSamples sub
  old : R.position.before.NoCut
  refined : input.NoCut
  width : FlagExponent input.m
  factor : Space input.n → ℝ
  prepared : ScheduledCalibratedInput input (paired.slot (R.paired.slot V.widthSlot)) width factor
  parameter : Fin (input.n+input.k)
  direct : ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in prepared.result.sourceFilter,
    c * prepared.result.field.monomial prepared.width y ≤
      |fderiv ℝ (ScheduledRatio.amplitude prepared.result prepared.width prepared.ratio) y
        (prepared.direction parameter)|
  limit : Tendsto (fun a => input.field.monomial width (input.anchors.point a) /
    ρ (selected (sub a))) atTop (𝓝 1)

namespace Independent

variable {R} {ρ : ℕ → ℝ} (U : R.Independent ρ)

def Moderate : Prop :=
  ∀ γ ∈ ScheduledReplayTail.inventory E R.position R.position.before.m,
    exponentOfCoordinates U.input.m (extendScaleCoefficient U.paired.node γ) < 0 →
      U.input.SourceModerate (-(extendScaleCoefficient U.paired.node γ)) (exponentCoordinates U.input.m U.width)

def argument := ScheduledCalibratedInput.original (C := U.change) (w := R.paired.slot V.widthSlot)
  U.same U.pass U.old U.refined U.prepared

abbrev Lift (order target : ℕ) :=
  ScheduledComparedLift E U.prepared.result R.position U.argument U.prepared.width U.prepared.ratio
    (U.selected ∘ U.sub ∘ U.prepared.openInput.clock) order target

theorem lift (laws : ScheduledPreparedRouteLaws source) (graph : E.GraphRecipe)
    (uncut : E.NoCut) (moderate : U.Moderate) (order target : ℕ) :
    Nonempty (U.Lift order target) :=
  ScheduledCalibratedInput.replay (change := U.change) laws R.member R.solved graph uncut
    U.same U.pass U.refined U.prepared U.strict U.index moderate order target

theorem axis (fresh : U.parameter ∉ range U.paired.position) :
    U.prepared.direction U.parameter (Fin.castAdd U.prepared.result.k U.argument.axis) = 0 := by
  apply U.prepared.axis_zero
  obtain ⟨_, _, i, hi, _⟩ := R.transverse
  intro j hj h
  have shift := U.pass.1 i
  have le : U.change.result.n ≤ U.input.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding U.paired.ordinary
  change i.val + 1 = U.change.result.n at hi
  have eq : U.paired.ordinary i = j := Fin.ext (by omega)
  apply fresh
  refine ⟨Fin.castAdd U.change.result.k i, ?_⟩
  erw [ScheduledPreparedRetention.position, Fin.addCases_left, eq, h]

theorem fresh_row (fresh : U.parameter ∉ range U.paired.position) (j) : U.prepared.direction U.parameter (row U.argument j) = 0 :=
  ScheduledCalibratedInput.fresh_rows (q := R.position) (change := U.change)
    (i := R.paired.slot V.widthSlot) U.same U.pass U.old U.refined U.prepared fresh j

end Independent

#print axioms Independent.lift
#print axioms Independent.axis
#print axioms Independent.fresh_row

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
