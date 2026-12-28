import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterBoundedLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterDescent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOutput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRatioCases
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReduced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScalar
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterUnboundedLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNumericalCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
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
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The completed active change at a visible center -/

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


namespace Output

variable {R} (Y₀ : R.Output)

include Y₀ in
/-- In numerical mode the bounded and unbounded transverse
ratios both give a full-dimensional chart carrying the original
scalar. No power of a future floor realization is needed.
Source: `05-elimination.tex:741–767,777–834`. -/
theorem lift_visible (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (uncut : H.endpoint.NoCut) (high : 1 < p)
    (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l) (hl : 0 < l)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (total : E.n + E.k = n + k) (sees : Visible V.width (scheduledSamples V.lower V.slot))
    (floor : V.TransverseFloor ∨ FloorNegligible V.width V.line.transverse) :
    Nonempty R.Lift := by
  rcases Y₀.alternatives laws.formation high hl sees floor with ⟨_, ⟨fit⟩⟩ | ⟨actual, large⟩
  · exact Y₀.bounded laws all uncut high multiple hl an coeff top total sees fit
  · obtain ⟨J, _⟩ := Y₀.unbounded laws all uncut high multiple hl an coeff top total sees actual large
    exact ⟨J⟩

end Output

namespace Lift

variable {R} (U : R.Lift)

abbrev result := U.actual.correction.result

theorem index : U.result.chain.index = H.index ∘ U.actual.atInput := by
  rw [U.actual.clock, R.indices, V.ambient_index, V.lower_clock, Independent.Realized.atInput, V.clock]
  rfl

theorem hits (a : ℕ) :
    R.paired.project (U.actual.replay.physical (U.result.anchors.point a)) = B.point (U.actual.atInput a) :=
  U.actual.atInput_point a

theorem same_slot (j : Fin (d+1)) :
    ∃ h : Fin (U.result.d+1), (∀ᶠ x in U.result.sourceFilter,
        (U.result.slots h).value =ᶠ[𝓝 x] (Y j).value ∘ R.paired.project ∘ U.actual.replay.physical) ∧
      ∀ᶠ a in atTop, scheduledSamples U.result h a = (Y j).value (B.point (U.actual.atInput a)) := by
  obtain ⟨h, read⟩ := original_slot (R := R) U.actual.replay U.actual.correction j
  refine ⟨h, read, ?_⟩
  filter_upwards [(U.result.near_self.tendsto_source strictMono_id).eventually read] with a on
  exact on.self_of_nhds.trans (congrArg (Y j).value (U.hits a))

end Lift

#print axioms Output.lift_visible
#print axioms Lift.index
#print axioms Lift.hits
#print axioms Lift.same_slot

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
