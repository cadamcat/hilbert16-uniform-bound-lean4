import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFiniteWindowFit
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorProduction
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledBoundedRecording
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledMemberPlan
import Hilbert16.CleanRoom.Calculus.ScheduledNativeRegistration
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawLocalWindowLift
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # The initial strip of a positive equation

Fix the order bound of the initial answer, then the background and
ray windows for that bound. The selected angles meet the cap of
the earlier source and of the frame. Restricting only the ordinary
room keeps the same working demands and reference distance.
Source: `03-separation.tex:91–112,142–172,1335–1354`,
`04-calculus.tex:34–77,199–241,505–537,735–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {V : ServedChart C} {ctx : PacketData C}
  {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {growth : PacketRequest m n k b → ℝ} {chart : ServedChart Out}

/-- The source may shrink its room and cap with the two jet orders.
Only the literal joinless seeds use this registration. -/
def ScheduledScalarData.JoinlessSources (P : ScheduledScalarData chart.carrier Out growth)
    (ctx : PacketData C) : Prop :=
  ∀ bound : ℕ, ∃ source : ScheduledSourceBounds m b,
    ∀ area ⊆ source.area, ∀ a : P.Answer, (P.working a).retainedJoins = ∅ →
      (P.working a).ordinary.larger ⊆ area →
      (P.working a).jetOrder ≤ bound → (P.working a).taylorOrder ≤ bound →
      (∀ j, (P.working a).maximumJoinEpsilon j ≤ source.ceiling j) →
      ∀ Q : ScheduledWindowCohort P area a ctx.uniform_forward_anchors.rateConstant, Q.HasSource ctx

namespace PreparedListAnswerData

variable (S : PreparedListAnswerData V L G)
  (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q)
  (inside : ∀ e, (L e).core.realDomain ⊆ C.realDomain)

set_option maxHeartbeats 4500000 in
theorem joinlessRecordings
    (initial : ∀ R, Nonempty (ScheduledInitialClass S R)) (windows : ChartWindowService V)
    (e : Fin v) (sources : (S.memberScalar shape inside e).JoinlessSources ctx)
    {area : Set (ComplexSpace n)} (B : ScheduledNativePlan ctx (S.memberScalar shape inside e) area)
    (step : ScheduledNativeState.Continues ctx (S.memberScalar shape inside e))
    (regime : PacketRegimeWitness (L e).core) (prepare : B.Rebases step)
    (order : ℕ) (coherence : PacketCoherence (L e).core order B.fitted) :
    (S.memberScalar shape inside e).JoinlessRecordings (B.datum step regime prepare order coherence) := by
  let P := S.memberScalar shape inside e
  intro Q free
  obtain ⟨U, paid, held, _, ten, _⟩ :=
    exists_paidRequestIn Q isOpen_univ (Set.mem_univ _) (fun _ => 1) (fun _ => one_pos)
  obtain ⟨cls⟩ := initial U
  obtain ⟨source, register⟩ := sources cls.orderBound
  obtain ⟨back, depth, ceiling, positive, rooms⟩ := windows
  obtain ⟨A, realA, jetsA⟩ := back V.order
  obtain ⟨W, jets, realW, serve⟩ := rooms cls.orderBound
  let cap := fun j => min (ceiling cls.orderBound j) (source.ceiling j)
  have pos (j) : 0 < cap j := lt_min (positive _ _) (source.positive _)
  obtain ⟨a, R, on, same, later, joins, _, jet, taylor, _⟩ :=
    cls.select (U.lowerAngles cap pos) (U.sameBeforeCeiling_lowerAngles cap pos)
      (by intro j hj; rw [show (U.lowerAngles cap pos).retainedJoins = ∅ from held.trans free] at hj; simp at hj)
  have pay : PaysFiniteRequest U R := (U.pays_lowerAngles cap pos).trans (pays_of_later later)
  have low (j) : R.maximumJoinEpsilon j ≤ cap j :=
    (later.1.2.2.2.2.2.1 j).trans (U.lowerAngles_below cap pos j)
  let N := W ∩ A ∩ source.area
  have real : RealNeighbourhood V.chart N :=
    ⟨(realW.opened.inter realA.opened).inter source.opened, ⟨⟨realW.contains, realA.contains⟩, source.contains⟩,
      fun x hx => realW.real x hx.1.1⟩
  obtain ⟨O, fit, sub, _⟩ := R.ordinary.bounded_refinement_within N real.opened real.contains
  have small : O.smaller ⊆ R.ordinary.smaller := (subset_closure.trans O.closure_inside).trans fit
  have large : O.larger ⊆ R.ordinary.larger := fit.trans (subset_closure.trans R.ordinary.closure_inside)
  have eq : ((S.working a).member e).ordinary = R.ordinary := congrArg PacketRequest.ordinary (same e)
  let x : P.Answer := (⟨(a, O), S.on_subset a _ _ (subset_univ _) on,
    eq.symm ▸ small, eq.symm ▸ large⟩, ⟨0, le_rfl⟩)
  have read : P.working x = R.withRoom O := congrArg (fun r => r.withRoom O) (same e)
  have noJoins : (P.working x).retainedJoins = ∅ := by rw [read]; exact joins.trans (held.trans free)
  have jet' : (P.working x).jetOrder ≤ cls.orderBound := by rw [read]; exact jet
  have taylor' : (P.working x).taylorOrder ≤ cls.orderBound := by rw [read]; exact taylor
  have angles (j) : (P.working x).maximumJoinEpsilon j ≤ cap j := by rw [read]; exact low j
  have within : (P.working x).ordinary.larger ⊆ N := sub
  refine ⟨x, N, depth, jets, ?_, noJoins, ?_, real, within,
    jetsA.on_subset (inter_subset_left.trans inter_subset_right),
    (serve V.power V.room le_rfl (P.admission x) jet' taylor'
      (fun j => (angles j).trans (min_le_left _ _))).monoRoom (inter_subset_left.trans inter_subset_left), ?_⟩
  · rw [read]
    exact refines_withRoom (paid.trans pay).refines small large
  · change 10 ≤ (P.working x).taylorOrder
    rw [read]
    exact ten.trans pay.refines.2.2.2.2.2.2.2.2.2.1
  · exact B.record step (fun t hz => ordinaryDomain_of_realRestriction regime (inside e) (P.ordinary x t hz))
      (register N inter_subset_right x noJoins within jet' taylor' (fun j => (angles j).trans (min_le_right _ _)))

#print axioms joinlessRecordings

end PreparedListAnswerData
end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
