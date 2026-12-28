import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FiniteCalculation
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedEdge
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalRequestSchedule
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.Separation.ChildRequestAt
/-! # The fitted child of a selected prepared answer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 4500000 in
/-- Select the actual fitted child only after its numerical angle is
fixed. The phase request is served at that answer's admission, while
the exact measured comparisons and the room inclusions are recorded on
the literal child. Source: `03-separation.tex:91–112,1065–1136,1211–1287,1335–1427`;
`04-calculus.tex:40–77,95–158`. -/
theorem calculationStep_for_child_at_admission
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
    (parent : P.Answer)
    (old : SelectedHistoryFamily (P.windowHistoryStates first paid joins service regime within below).availability 2
      (P.working parent))
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    (p : Fin m) (ell : Space m) (c ε : ℝ) (eps0 : 0 < ε)
    (before : ∀ j ∈ (P.working parent).retainedJoins, j < p)
    (fits : OrdinaryRoomFits C (P.working parent) (childRequestAt C (P.working parent) p ell c ε eps0))
    (advance : P.Answer → ℝ) :
    let H := P.windowHistoryStates first paid joins service regime within below
    ∃ (reply : P.Answer) (Z : SelectedHistoryFamily H.availability 2 (P.working reply)),
      PaysFiniteRequest (childRequestAt C (P.working parent) p ell c ε eps0) (P.working reply) ∧
      (P.working reply).retainedJoins = insert p (P.working parent).retainedJoins ∧
      CalculationStep old Z ∧ WindowTrackedFamily V near growth Z.family Z.evaluation ∧
      advance reply ≤ (Z.family.test 0).workingAnchor - (old.family.test 0).workingAnchor ∧
      SelectedRateEstimates Z growth ∧ SelectedReplyEstimates Z ∧
      (ClockValuesAtMost old.family.threshold 0 → ClockValuesAtMost Z.family.threshold 0) ∧
      (∀ i sign j, ((Z.family.test i).geometry.room sign j).domain ⊆
        ((old.family.test i).geometry.room sign j).domain) ∧
      ∀ i, (Z.history i : PreparedTrackedState near P).answer = reply := by
  let R := P.working parent
  let ask := childRequestAt C R p ell c ε eps0
  let phased := withPhase ask (R.backstep + 1)
  have extension : LaterRequestExtension R phased :=
    withPhase_later _ (childRequestAt_extension R p ell before c ε eps0)
  obtain ⟨reply, pays, later, keeps, admits⟩ := P.later parent phased extension
  have sameRoom : R.withRoom phased.ordinary = R := by
    change R.withRoom R.ordinary = R
    cases R
    rfl
  have roomFit : OrdinaryRoomFits C (R.withRoom phased.ordinary) phased := by
    rw [sameRoom]
    exact withPhase_fits _ fits
  have contains : R.ordinary.larger ⊆ (P.working reply).ordinary.larger := (admits roomFit).1
  have range i sign j z (inside : z ∈ ((old.family.test i).geometry.room sign j).domain) :
      (old.family.test i).ordinary.value z ∈ (P.working reply).ordinary.larger := by
    apply contains
    refine ((old.family.test i).full_ordinary_range sign j z inside ?_).2
    rw [← (old.family.test i).geometry_backstep,
      ← (old.family.test i).geometry.common_start sign j]
    exact inside.1.le
  have payment : PaysFiniteRequest ask (P.working reply) :=
    ⟨(withPhase_refines ask _).trans pays.refines, pays.buffers, pays.safe, pays.collar⟩
  have longer : R.backstep < (P.working reply).backstep :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans pays.refines.2.2.2.2.2.2.2.2.2.2.1)
  have word : [] ∈ (P.working reply).derivatives := pays.refines.2.2.1 (Finset.mem_insert_self _ _)
  obtain ⟨Z, step, held', past, _, rates, estimates, clocks, room, stored⟩ :=
    calculationStep_at_admitted_answer P first paid joins service regime within below window backgrounds old held reply
      later longer word range payment (advance reply)
  exact ⟨reply, Z, payment, keeps, step, held', past, rates, estimates, clocks, room, stored⟩

#print axioms calculationStep_for_child_at_admission

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
