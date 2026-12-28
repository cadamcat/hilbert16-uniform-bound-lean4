import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FiniteCalculation
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowChild
import Hilbert16.CleanRoom.Calculus.ReservedWindowMeasuredChain
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedChild
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalTrackedAdvance
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WorkingMeasuredSiblings
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # Coupling the prepared child on the measured window -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}

private def PreparedChildSelection
    (P : PreparedScalarAnswers V.carrier C growth)
    {plan : ∀ R, PlannedPacketRequest C R} (A : PacketAvailability C plan) (rate : ℝ)
    (near : Set (ComplexSpace n)) : Prop :=
  ∀ (parent : P.Answer) (old : SelectedHistoryFamily A rate (P.working parent)),
    WindowTrackedFamily V near growth old.family old.evaluation →
    ∀ (p : Fin m) (ell : Space m) (c ε : ℝ) (eps0 : 0 < ε),
      (∀ j ∈ (P.working parent).retainedJoins, j < p) →
      OrdinaryRoomFits C (P.working parent) (childRequestAt C (P.working parent) p ell c ε eps0) →
      ∀ advance : P.Answer → ℝ,
      ∃ (reply : P.Answer) (Z : SelectedHistoryFamily A rate (P.working reply)),
        PaysFiniteRequest (childRequestAt C (P.working parent) p ell c ε eps0) (P.working reply) ∧
        (P.working reply).retainedJoins = insert p (P.working parent).retainedJoins ∧
        CalculationStep old Z ∧ WindowTrackedFamily V near growth Z.family Z.evaluation ∧
        advance reply ≤ (Z.family.test 0).workingAnchor - (old.family.test 0).workingAnchor ∧
        SelectedRateEstimates Z growth ∧ SelectedReplyEstimates Z ∧
        (ClockValuesAtMost old.family.threshold 0 → ClockValuesAtMost Z.family.threshold 0) ∧
        ∀ i sign j, ((Z.family.test i).geometry.room sign j).domain ⊆
          ((old.family.test i).geometry.room sign j).domain

private theorem PreparedChildSelection.congr
    {P : PreparedScalarAnswers V.carrier C growth}
    {plan plan' : ∀ R, PlannedPacketRequest C R} {A : PacketAvailability C plan} {A' : PacketAvailability C plan'}
    {rate rate' : ℝ} (samePlan : plan = plan') (same : HEq A A') (sameRate : rate = rate') :
    PreparedChildSelection P A rate near → PreparedChildSelection P A' rate' near := by
  subst plan'
  subst rate'
  have eq := eq_of_heq same
  subst A'
  exact id

set_option maxHeartbeats 4500000 in
/-- The measured siblings pay the angle and common advance of the fitted
answer. A datum on these same prepared histories couples its actual
literal reply, and its cofinal tails have the same certification.
Source: `03-separation.tex:91–112,1236–1287,1335–1427`; `04-calculus.tex:40–77,504–532`. -/
theorem preparedWindowChildResponses
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (planEq : (fun R => (P.cuts (first R)).plan (paid R)) = D.plan)
    (supplyEq : HEq (P.windowHistoryStates first paid joins service regime within below).availability D.pathSupply)
    (rateEq : D.uniform_forward_anchors.rateConstant = 2)
    (growthEq : D.uniform_forward_anchors.growthBound = growth)
    (certify : ∀ R (S : ControlledHistoryFamily D R), D.uniform_forward_anchors.certified R S ↔
      ∃ a : P.Answer, P.working a = R ∧ WindowTrackedFamily V near growth S.family S.evaluation) :
    WindowChildResponses D V near growth := by
  have chooseChild : PreparedChildSelection P D.pathSupply D.uniform_forward_anchors.rateConstant near := by
    refine PreparedChildSelection.congr planEq supplyEq rateEq.symm ?_
    intro parent old held p ell c ε eps0 before fits advance
    obtain ⟨a, Z, payment, joins, step, tracked, past, rates, estimates, clocks, room, _⟩ :=
      calculationStep_for_child_at_admission P first paid joins service regime within below window backgrounds
        parent old held p ell c ε eps0 before fits advance
    exact ⟨a, Z, payment, joins, step, tracked, past, rates, estimates, clocks, room⟩
  refine ⟨?_, ?_⟩
  · intro p ell focus c hp U held fits old oldClock parentClock familyClock
    obtain ⟨parent, stored, _⟩ := (certify _ _).mp focus.certified
    rcases focus with ⟨R, S, coupling, width, certified⟩
    dsimp only at stored
    subst R
    let focus : TerminalWorkingPrefix D p ell := ⟨P.working parent, S, coupling, width, certified⟩
    obtain ⟨ε, κ, earlier, eps0, k0, _, small, smallκ, leads⟩ := WorkingEarlierUpgrades.exists_measured_child_controls (P := focus) U
    obtain ⟨δ, d0, gap⟩ := childGapAt (C := C) p ell c
    have before (j : Fin m) (hj : j ∈ (P.working parent).retainedJoins) : j < p := by
      apply (focus.member 0).no_later_joins
      rw [focus.coupling.history 0, focus.source.request 0]
      exact hj
    obtain ⟨a, Z, payment, joins', step, tracked, past, rates, estimates, clocks, room⟩ :=
      chooseChild parent S held p ell c ε eps0 before (fits ε eps0) (fun a => (P.working a).backstep + earlier)
    have capPaid : (P.working a).maximumJoinEpsilon p ≤ ε := by
      have le := payment.refines.2.2.2.2.2.1 p
      have asked : (childRequestAt C (P.working parent) p ell c ε eps0).maximumJoinEpsilon p =
          min ((P.working parent).maximumJoinEpsilon p) ε := by simp [childRequestAt]
      exact (le.trans_eq asked).trans (min_le_right _ _)
    have angle : Z.controls.epsilon p ≤ ε := by
      rw [← Z.controls.epsilon_fixed 0 p]
      exact ((Z.family.test 0).join_epsilon_guard p).trans capPaid
    have advance c' hc : (P.working a).backstep + (U c' hc).lead ≤
        (Z.family.test 0).workingAnchor - (focus.source.family.test 0).workingAnchor :=
      (add_le_add_right ((le_max_right _ _).trans (leads c' hc)) (P.working a).backstep).trans past
    have earlierClock c' hc : ClockValuesAtMost (U c' hc).far earlier :=
      fun e he clock => (le_clockValue he clock).trans ((le_max_left _ _).trans (leads c' hc))
    have ownClock := clocks familyClock
    have certifiedZ : D.uniform_forward_anchors.certified (P.working a) Z :=
      (certify _ _).mpr ⟨a, rfl, tracked⟩
    have rateBounds : SelectedRateEstimates Z D.uniform_forward_anchors.growthBound := growthEq.symm ▸ rates
    obtain ⟨donor, request, exactZ, control, packet, inner, _⟩ :=
      focus.of_answeredChild c hp U ε κ δ eps0 k0 d0 small smallκ gap Z eps0 payment.refines
        joins' angle step certifiedZ advance rateBounds estimates oldClock parentClock ownClock earlierClock
    rcases donor with ⟨W', source, coupled, win, certified'⟩
    dsimp only at request exactZ
    subst W'
    have selectedSource := eq_of_heq exactZ
    subst source
    exact ⟨⟨P.working a, Z, coupled, win, certified'⟩, step, room, tracked, ownClock, _, control, packet, inner⟩
  · intro p ell parent held n
    obtain ⟨a, request, _⟩ := (certify _ _).mp parent.certified
    exact (certify _ _).mpr ⟨a, request, held.reindex (fun i => i + n)⟩

#print axioms preparedWindowChildResponses

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
