import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorProduction
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledFixedWindowWords
import Hilbert16.CleanRoom.Calculus.ScheduledMemberPlan
import Hilbert16.CleanRoom.Calculus.ScheduledNativeRegistration
import Hilbert16.CleanRoom.Calculus.ScheduledNegativeLabelValues
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.ScheduledWordStores
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The native data needed for a marked member

The scalar plans are chosen from the retained word list itself. The
ordinary room of a fitted schedule belongs to the original context.
The context supplies continuation and rebase on bounded states, and
its admitted strips supply the cofinal sources of the chosen answers.
Source: `03-separation.tex:91–112,142–147,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,356–402,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K Out : PacketCore Tag F n b} {V : ServedChart K} {L : Fin v → FrameAtom K}
  {G : Fin v → PacketRequest m n k b → ℝ} {growth : PacketRequest m n k b → ℝ}
  {ctx : PacketData K} {U : ServedChart Out}

/-- The two kinds of continuation of a bounded plan, with cofinal
source histories on the strips of its admitted answers. -/
structure ScheduledScalarData.NativeService (ctx : PacketData K) (P : ScheduledScalarData U.carrier Out growth)
    (near : Set (ComplexSpace n)) (depth : RayDepth U.chart) : Prop where
  continuePlan : ∀ B : ScheduledNativePlan ctx P near,
    ∃ advance : ScheduledNativeState.Continues ctx P, B.Rebases advance
  sources : ∀ (a : P.Answer) jets, (P.working a).ordinary.larger ⊆ near →
    WindowServesRoomsWith U.chart U.mark U.order U.power near depth jets (P.admission a) →
    ∀ Q : ScheduledWindowCohort P near a ctx.uniform_forward_anchors.rateConstant, Q.HasSource ctx

def PreparedListAnswerData.NativeService (S : PreparedListAnswerData V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (power : chart.carrier.sidePower = V.carrier.sidePower) (depth : RayDepth chart.chart)
    (ctx : PacketData K) : Prop :=
  ∀ (near : Set (ComplexSpace n)) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j),
    RealNeighbourhood chart.chart near → WindowBackgroundsIn chart.chart near chart.order →
    let scalar := (S.scheduledScalar shape e).withCarrier chart.carrier room background power
    (scalar.withAngularCap (shape e) cap positive).NativeService ctx near depth

theorem PreparedListAnswerData.fittedStores (S : PreparedListAnswerData V L G)
    (initial : ∀ R, Nonempty (ScheduledInitialClass S R))
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (power : chart.carrier.sidePower = V.carrier.sidePower) (depth : RayDepth chart.chart)
    (regime : PacketRegimeWitness (L e).core) (inside : (L e).core.realDomain ⊆ K.realDomain)
    (order : ℕ) (coherent : ∀ plan : ∀ R, PlannedPacketRequest (L e).core R, PacketCoherence (L e).core order plan)
    (carrier : ctx.carrier = V.carrier) (carried : CarriedHistories ctx ctx.availability)
    (rate : ctx.uniform_forward_anchors.rateConstant = 2)
    (native : S.NativeService shape e chart room background power depth ctx) :
    S.FittedNativeHistoryStores shape e chart room background power depth := by
  intro near O jets cap positive original scalar P seed ell p a schedule area backgrounds within _ ten serves
  obtain ⟨B, _⟩ := S.nativePlan initial shape e chart room background power carrier carried area cap positive
  have service := native near cap positive area backgrounds
  obtain ⟨advance, prepare⟩ := service.continuePlan B
  have paid (h : P.Answer) (present : h ∈ schedule.answers) : (P.working h).ordinary.larger ⊆ near := by
    rw [(serves h present).1]
    exact within
  exact B.historyStore advance regime prepare order (coherent _) rate seed schedule area backgrounds
    (paid seed schedule.seed_mem) ten (fun h present => (serves h present).2)
    (ordinaryDomain_of_realRestriction regime inside)
    (fun h present => service.sources h jets (paid h present) (serves h present).2)

#print axioms PreparedListAnswerData.fittedStores

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
