import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.PreparedWindowHistories
import Hilbert16.CleanRoom.Calculus.PreparedWindowTerminal
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameLead
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawLocalWindowLift
import Hilbert16.CleanRoom.Tools.JointLawRealWindowLift
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.CleanRoom.Tools.JointLawWindowReferenceService
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.SuccessorFamilies
/-! # The prepared bounded lift at a prescribed angular ceiling -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Sample one chosen prepared answer at a prescribed input ceiling.
The sampled history has the same admissibility, clock, and working
cut as the bounded point lift.
Source: `03-separation.tex:91–147,1211–1299,1335–1392` and
`04-calculus.tex:46–77,695–817`. -/
abbrev PreparedBoundedPointSamplesAt (R : PacketRequest m n k b)
    (admits : ControlledHistoryFamily D R → Prop) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (cap : Fin m → ℝ) (jets : ℕ) (side width : ℝ) : Prop :=
    ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
      (∀ j, W.maximumJoinEpsilon j ≤ cap j) → W.ordinary.larger ⊆ R.ordinary.smaller →
    ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag) (controls : FamilyControls m),
      A.WithinWindowControls controls → D.carrier.Carries A → (∀ i, lift i = mark (A.test i).path.freeLog) →
      ∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m),
        ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
          (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) → (∀ q, 0 ≤ signedHeight sign (z q)) →
          (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
          (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max Lc 0) ≤ (z q).re) →
          (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
            ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
          ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R), StrictMono ψ ∧ admits S ∧
            ClockValuesAtMost S.family.threshold 0 ∧ BoundedTestStrips S.family.test ∧
            WithinControls S.family K H side ∧
            (∀ q, (S.family.test q).workingAnchor - R.backstep + Lc ≤ (z (ψ q)).re) ∧
            ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (S.family.test q) (S.evaluation q)
              sign j (z (ψ q))

/-- The lift on the chosen prepared answer at a prescribed input ceiling. -/
abbrev PreparedBoundedPointLiftAt (P : PreparedTerminalSuccessors D) (a : P.Answer)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (cap : Fin m → ℝ) : Prop :=
  ∃ (jets : ℕ) (side width : ℝ), PreparedBoundedPointSamplesAt (P.request a) (P.admits a) mark cap jets side width

namespace OwnAnswers

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "WindowHistories" => (P.windowTrackedHistories service regime within)

set_option maxHeartbeats 4500000 in
/-- The native window service reads a prescribed cap when four times
that cap fits the actual angles of the selected working answer.
Source: `03-separation.tex:91–147,1211–1299,1335–1392` and
`04-calculus.tex:46–77,695–817`. -/
theorem preparedBoundedPointLiftAt_of_nativeWindow
    (later : (WindowHistories).LaterFamilies) (targets : (WindowHistories).TargetFamilies)
    (probes : (WindowHistories).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) (a : P.answers.Answer)
    (localFit : (P.answers.working a).ordinary.larger ⊆ near)
    {depth : RayDepth V.chart} {side lead : ℝ} {jets : ℕ}
    (served : WindowServesRoomsAt V.chart V.mark V.order V.power near depth jets (P.answers.working a) side lead)
    (lead0 : 0 ≤ lead) (outputTaylor : 10 ≤ (P.answers.working a).taylorOrder)
    (cap : Fin m → ℝ) (capFit : ∀ j, 4 * cap j ≤ (P.answers.working a).maximumJoinEpsilon j) :
    PreparedBoundedPointLiftAt
      (P.windowTerminalSuccessors (within := within) later targets probes order coherence
        (P.answers.working a).ordinary localFit window backgrounds) a V.mark cap := by
  let R := P.answers.working a
  have localService : WindowServesRoomsAt V.chart V.mark V.order V.power R.ordinary.larger depth jets R side lead :=
    served.raiseLead le_rfl localFit
  have localRoom : RealNeighbourhood V.chart R.ordinary.larger :=
    ⟨R.ordinary.larger_open, R.ordinary.closure_inside (subset_closure R.ordinary.contains_germ),
      fun x hx => service.neighbourhood.real x (localFit hx)⟩
  have localBackgrounds := backgrounds.on_subset localFit
  obtain ⟨referenceOrder, early, _, _, reference⟩ :=
    exists_windowLiftReference_atService localRoom regime R subset_rfl (minimum := 0)
      lead0 localService localBackgrounds
  obtain ⟨pointOrder, width, points⟩ :=
    exists_windowTrackedPoints_along_realPool_withGeometry P a regime localService lead0 localBackgrounds
      subset_rfl localRoom outputTaylor
  refine ⟨max referenceOrder pointOrder, side, early + width, ?_⟩
  intro W jet taylor minSide angles fits ι A marks controls held carried seed
  have angular : A.InAngularRooms := ⟨controls.angles, held.hard.side, held.hard.rooms⟩
  obtain ⟨B⟩ := reference A (V.carrier_carries.mp carried) ((le_max_left _ _).trans jet)
    ((le_max_left _ _).trans taylor) fits angular held.explicit held.floor
  have read := points B fits minSide
    (fun j => (mul_le_mul_of_nonneg_left (angles j) (by norm_num)).trans (capFit j))
    ((le_max_right _ _).trans jet) ((le_max_right _ _).trans taylor) held.buffers held.explicit marks seed
  obtain ⟨K, G, samples⟩ := WindowTrackedPointsAtWithGeometry.forget P
    (WindowTrackedPointsAlongWithGeometry.fixed P read)
  refine ⟨K, G, fun Lc sign j i z room heights below distance far => ?_⟩
  obtain ⟨ψ, B, E, _, uniform, strict, tracked, forward, _, anchors, rate, bounds, strip, _, past, reads⟩ :=
    samples Lc sign j i z room heights below distance far
  obtain ⟨T, same, exact, _, localStrip, clock, mark⟩ :=
    exists_windowHistoryOnRates (within := within) a tracked localFit forward uniform anchors rate
  have tests (q : ℕ) : T.family.test q = B.test q := congrArg (fun A => A.test q) same
  refine ⟨ψ, T, strict, ⟨exact, localStrip⟩, clock, ?_, ?_, fun q => ?_, fun q => ?_⟩
  · rwa [same]
  · rw [same]
    exact ⟨fun e he => bounds.1 (rateGapThreshold_shape B he).2, bounds.2⟩
  · rw [tests q]
    exact past q
  · obtain ⟨atInput, atMark, rest⟩ := reads q
    refine ⟨?_, (mark q).trans atMark, ?_⟩
    · rwa [tests q]
    · rwa [tests q]

#print axioms preparedBoundedPointLiftAt_of_nativeWindow

end OwnAnswers
end Hilbert16.CleanRoom.JointGrowth
