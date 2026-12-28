import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.ScheduledDirectState
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledItemContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourceExtension
import Hilbert16.CleanRoom.Calculus.ScheduledStableSeed
import Hilbert16.CleanRoom.Calculus.ScheduledWorkingPlans
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common frame for the native scalar of a solved list

Fix the ordinary room and the minimum of the two geometric ceilings.
At every smaller cap the initial plans and every continued answer
are admissible on that room, for all orders of the scalar.
Source: `03-separation.tex:91–147,191–205,1335–1354`,
`04-calculus.tex:34–77,199–241,704–817,927–939,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Hilbert16.CleanRoom.Series
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {Y : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} {D : PreparedListAnswerData V Y g}

structure DirectWindowPlan (P : ScheduledScalarData V.carrier C growth)
    (near : Set (ComplexSpace n)) extends ScheduledAnchorPlan P near where
  service : RoomService V near
  regime : PacketRegimeWitness C
  selected : P.ItemContinuation
  below : ∀ a, service.Below (P.admission a)
  ten : ∀ R, 10 ≤ (P.working (first R)).taylorOrder
  safe : ∀ R, (P.working (first R)).safeIntervalLength ≤ 1
  stable : SelectedPlanBounds (fun R => P.working (first R)) (fun R => P.reserve (first R))
  cap : Fin m → ℝ
  limit : ∀ a j, (P.admission a).maximumJoinEpsilon j ≤ cap j
  window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
    (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
    ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q
  backgrounds : WindowBackgroundsIn V.chart near V.order

theorem PreparedListAnswerData.directPlans (initial : D.MeasuredFirst) (serve : D.EntryContinuations)
    (shape : ∀ e R Q, R.SameGrowthShape Q → g e R = g e Q) (e : Fin v)
    (inside : (Y e).core.realDomain ⊆ C.realDomain)
    (fixed : CommonFrameRooms V near) (regime : PacketRegimeWitness (Y e).core) :
    ∃ (upper : Fin m → ℝ), (∀ j, 0 < upper j) ∧ ∀ cap positive, (∀ j, cap j ≤ upper j) →
      Nonempty (DirectWindowPlan (D.cappedMember shape e inside cap positive) near) := by
  let U := V.toMember (Y e) inside
  have common : CommonFrameRooms U near := fixed
  let service := common.service
  obtain ⟨real, bg, ray, top, top0, all⟩ := common
  let upper j := min (service.ceiling 0 j) (top j)
  refine ⟨upper, fun j => lt_min (service.ceiling_positive 0 j) (top0 j), fun cap positive low => ?_⟩
  let P := D.cappedMember shape e inside cap positive
  obtain ⟨first, paid, joins, within, ten, safe, stable⟩ :=
    D.stableSeed initial shape e inside real.opened real.contains cap positive
  have angles (a : P.Answer) (j) : (P.admission a).maximumJoinEpsilon j ≤ upper j :=
    (((D.scheduledScalar shape e).working a).lowerAngles_below cap positive j).trans (low j)
  let seed : ScheduledAnchorPlan P near :=
    ⟨shape e, first, paid, joins, within⟩
  refine ⟨⟨seed, service, regime, serve.capped shape e inside cap positive, ?_, ten, safe, stable, top,
    fun a j => (angles a j).trans (min_le_right _ _), ?_, bg _⟩⟩
  · intro a
    exact ⟨max (P.admission a).jetOrder (P.admission a).taylorOrder, le_max_left _ _, le_max_right _ _,
      fun j => (angles a j).trans (min_le_left _ _)⟩
  · intro B Q jet taylor small
    obtain ⟨jets, read⟩ := all B
    exact ⟨ray, jets, read U.power U.room le_rfl Q jet taylor small⟩

#print axioms PreparedListAnswerData.directPlans

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
