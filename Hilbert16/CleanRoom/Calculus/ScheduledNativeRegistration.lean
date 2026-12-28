import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorProduction
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledNegativeLabelValues
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.ScheduledWindowStore
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.SuccessorFamilies
/-! # Registration at the actual reference of a scheduled answer

The comparison names, input paths, angles, and marks of the earlier
admission survive the restriction by the scalar's reserve. A cofinal
source certificate therefore records the very sequence of measured
states used in the separation calculation.
Source: `03-separation.tex:91–112,142–147,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.Separation Cleanup
open scoped Topology
open private polynomialStateOnContext_of_heq from Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
open private state_read from Hilbert16.CleanRoom.Tools.JointLawCarriedStates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {V : ServedChart Out}
  {growth : PacketRequest m n k b → ℝ} {near : Set (ComplexSpace n)} {ctx : PacketData C}
  {P : ScheduledScalarData V.carrier Out growth} {a : P.Answer}

/-- A native family chosen at the reference strip, before restriction
to the later working cut. -/
def ScheduledWindowCohort.HasSource (ctx : PacketData C)
    (Q : ScheduledWindowCohort P near a ctx.uniform_forward_anchors.rateConstant) : Prop :=
  ∃ (R : PacketRequest m n k b) (A : ControlledHistoryFamily ctx R) (index : ℕ → ℕ),
    Tendsto index atTop atTop ∧ ctx.uniform_forward_anchors.certified R A ∧
    HeldAngleFit (P.working a) R ∧ R.retainedJoins = (P.working a).retainedJoins ∧
    ExpressionsKept A.family Q.reference ∧ ExpressionsKept Q.reference A.family ∧
    ∀ q, let T := A.family.test (index q)
         let U := Q.family.test q
         SamePacketPath T U ∧ T.workingAnchor ≤ U.workingAnchor ∧ T.geometry.commonStart ≤ U.geometry.commonStart ∧
           V.mark U.path.freeLog = (A.evaluation (index q)).lift ∧
           U.geometry.sidePower ≤ T.geometry.sidePower ∧ U.geometry.epsilon = T.geometry.epsilon ∧
           ∀ sign j u, U.geometry.commonStart < u →
             (U.geometry.room sign j).good u = (T.geometry.room sign j).good u

namespace ScheduledNativePlan

variable (B : ScheduledNativePlan ctx P near) (advance : ScheduledNativeState.Continues ctx P)

set_option maxHeartbeats 4700000 in
/-- Each reference family and its literal restriction have the same
source, including the comparison names in both directions. -/
theorem record {area : Set (ComplexSpace n)}
    (inside : ∀ t : Space n, Blueprint.complexify t ∈ (P.working a).ordinary.larger → t ∈ C.ordinaryDomain)
    (sources : ∀ Q : ScheduledWindowCohort P area a ctx.uniform_forward_anchors.rateConstant, Q.HasSource ctx) :
    ScheduledWindowRecording P area a (B.certified advance (P.working a)) := by
  intro Q
  obtain ⟨R, A, index, cofinal, certificate, fit, joins, names, back, onSource⟩ := sources Q
  let native (q : ℕ) := A.history (index q)
  let N (q : ℕ) := ctx.availability.state (native q)
  have project (q : ℕ) :
      PolynomialStateOnContext (Q.state q) ((N q).family.test ()) ((N q).evaluation ()).lift := by
    obtain ⟨path, anchor, start, marks, _, angles, good⟩ := onSource q
    apply polynomialStateOnContext_of_heq (A.request (index q)) (A.tests (index q)) (A.lifts (index q))
    exact ⟨path, anchor, start, (Q.tracked.lifts q).trans marks, congrFun angles, good⟩
  have side (q : ℕ) : ((Q.state q).family.test ()).geometry.sidePower ≤
      ((N q).family.test ()).geometry.sidePower :=
    state_read (A.request (index q)) (A.tests (index q))
      (fun _ T => ((Q.state q).family.test ()).geometry.sidePower ≤ T.geometry.sidePower) (onSource q).2.2.2.2.1
  let stored (q : ℕ) : ScheduledNativeState ctx P :=
    ⟨⟨Q.state q, native q, project q, fun L paid => (Q.tracked.member q).labels L paid⟩, a, rfl,
      (A.request (index q)).symm ▸ fit, (congrArg PacketRequest.retainedJoins (A.request (index q))).trans joins,
      side q, inside⟩
  exact ⟨stored, fun _ => rfl, ⟨⟨R, A, index, cofinal, ⟨fun _ => rfl, names, back⟩, certificate⟩,
    fun L paid => Q.tracked.labels L paid.refines⟩⟩

theorem tails (regime : PacketRegimeWitness Out) (prepare : B.Rebases advance)
    (order : ℕ) (coherence : PacketCoherence Out order B.fitted) :
    TrackedCertificatesOnTails V near (B.datum advance regime prepare order coherence) growth := by
  intro R T certificate _ N
  exact UniformForwardAnchorProduction.CofinalTransportCertificate.reindex
    ctx.uniform_forward_anchors (B.base advance) certificate (fun i => i + N) (tendsto_add_atTop_nat N)

/-- The measured source families cover all answers of the single
finite schedule on the fitted ordinary box. -/
theorem historyStore (regime : PacketRegimeWitness Out) (prepare : B.Rebases advance)
    (order : ℕ) (coherence : PacketCoherence Out order B.fitted)
    (rate : ctx.uniform_forward_anchors.rateConstant = 2)
    (seed : P.Answer) {ell : Space m} {p : Fin m} {u : ℝ} (schedule : ScheduledNegativeLabel P seed ell p u)
    (room : RealNeighbourhood V.chart near) (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (within : (P.admission seed).ordinary.larger ⊆ near) (ten : 10 ≤ (P.admission seed).taylorOrder)
    {depth : RayDepth V.chart} {jets : ℕ}
    (windows : ∀ h ∈ schedule.answers,
      WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets (P.admission h))
    (inside : Out.ordinaryDomain ⊆ C.ordinaryDomain)
    (sources : ∀ h ∈ schedule.answers,
      ∀ Q : ScheduledWindowCohort P near h ctx.uniform_forward_anchors.rateConstant, Q.HasSource ctx) :
    ScheduledHistoryStore V near P seed schedule depth jets :=
  ScheduledHistoryStore.of_windowRecordings V near (B.datum advance regime prepare order coherence)
    P seed schedule regime room within ten backgrounds windows
    (B.tails advance regime prepare order coherence) rate
    (fun h present => B.record advance (fun t hz => inside (P.ordinary h t hz)) (sources h present))

#print axioms historyStore
#print axioms record
#print axioms tails

end ScheduledNativePlan
end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
