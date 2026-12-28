import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FiniteCalculation
import Hilbert16.CleanRoom.Calculus.ReservedWindowSuccessor
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
/-! # A stored finite-calculation edge on an ordinary window -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : OwnAnswers V growth}
  {S : RoomService V near} {regime : PacketRegimeWitness C} {within : P.FirstRoomsIn S}

/-- A bounded window continuation realizes the planned edge on the
chosen answer, at the same paths and joined contours as its parent.
The anchor shift pays the prescribed advance as well as the new
working cut. The same reply supplies the rate estimates, and its room
domains lie in those of the parent.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1354`; `04-calculus.tex:46–77,95–158`. -/
theorem calculationStep_atReservedAnswer_after_withRooms {bound : ℕ} {cap : Fin m → ℝ}
    (service : ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
      (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) {R Q : PacketRequest m n k b}
    (old : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply
      (P.windowTrackedHistories S regime within).rate R)
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    (a' : P.answers.Answer) (later : LaterRequestExtension R (P.answers.working a'))
    (shorter : R.backstep < (P.answers.working a').backstep)
    (word : [] ∈ (P.answers.working a').derivatives)
    (jet : (P.answers.working a').jetOrder ≤ bound) (taylor : (P.answers.working a').taylorOrder ≤ bound)
    (capped : ∀ j, (P.answers.working a').maximumJoinEpsilon j ≤ cap j)
    (range : ∀ i sign j z, z ∈ ((old.family.test i).geometry.room sign j).domain →
      (old.family.test i).ordinary.value z ∈ (P.answers.working a').ordinary.larger)
    (payment : PaysFiniteRequest Q (P.answers.working a')) (advance : ℝ) :
    ∃ Z : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply
      (P.windowTrackedHistories S regime within).rate (P.answers.working a'),
      CalculationStep old Z ∧ (P.windowTrackedHistories S regime within).certified _ Z ∧
        advance ≤ (Z.family.test 0).workingAnchor - (old.family.test 0).workingAnchor ∧
        Z.GrowthAt Q growth ∧ SelectedRateEstimates Z growth ∧ SelectedReplyEstimates Z ∧
        (ClockValuesAtMost old.family.threshold 0 → ClockValuesAtMost Z.family.threshold 0) ∧
        (∀ i sign j, ((Z.family.test i).geometry.room sign j).domain ⊆
          ((old.family.test i).geometry.room sign j).domain) ∧
        ∀ i, (Z.history i).answer = a' := by
  obtain ⟨shift, nonnegative, covers, serve⟩ := windowSuccessor_atReservedAnswer_withRates service backgrounds old held a'
    later shorter word jet taylor capped range
  let chosen := max shift advance
  have above : shift ≤ chosen := le_max_left _ _
  obtain ⟨Z, exactZ, floor, moved, expressions, clock, phase, certified, _, rooms, rates, estimates, clocks, stored⟩ :=
    serve chosen above
  have anchor : advance ≤ (Z.family.test 0).workingAnchor - (old.family.test 0).workingAnchor := by
    rw [(moved 0).2.1, add_sub_cancel_left]
    exact le_max_right _ _
  have backstep : (P.answers.working a').backstep ≤ R.backstep + chosen :=
    covers.trans (add_le_add_right above R.backstep)
  refine ⟨Z, ⟨later, exactZ, floor, expressions, clock, phase, ⟨chosen, nonnegative.trans above, backstep, moved⟩⟩,
    certified, anchor, fun U extension => ?_, rates, estimates, clocks, rooms, stored⟩
  obtain ⟨_, _, tracked⟩ := certified
  have values := tracked.labels U (extension.refines.trans payment.refines)
  refine ⟨values, fun i => ?_⟩
  obtain ⟨_, state⟩ := exactZ i
  rw [state]
  exact framePolyLabelGrowth_reindex _ _ _ _ _ values

/-- A bounded window continuation realizes the planned edge on the
chosen answer, at the same paths and joined contours as its parent.
The anchor shift pays the prescribed advance as well as the new
working cut, and the same reply supplies the rate estimates.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1354`; `04-calculus.tex:46–77,95–158`. -/
theorem calculationStep_atReservedAnswer_after {bound : ℕ} {cap : Fin m → ℝ}
    (service : ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
      (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) {R Q : PacketRequest m n k b}
    (old : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply
      (P.windowTrackedHistories S regime within).rate R)
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    (a' : P.answers.Answer) (later : LaterRequestExtension R (P.answers.working a'))
    (shorter : R.backstep < (P.answers.working a').backstep)
    (word : [] ∈ (P.answers.working a').derivatives)
    (jet : (P.answers.working a').jetOrder ≤ bound) (taylor : (P.answers.working a').taylorOrder ≤ bound)
    (capped : ∀ j, (P.answers.working a').maximumJoinEpsilon j ≤ cap j)
    (range : ∀ i sign j z, z ∈ ((old.family.test i).geometry.room sign j).domain →
      (old.family.test i).ordinary.value z ∈ (P.answers.working a').ordinary.larger)
    (payment : PaysFiniteRequest Q (P.answers.working a')) (advance : ℝ) :
    ∃ Z : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply
      (P.windowTrackedHistories S regime within).rate (P.answers.working a'),
      CalculationStep old Z ∧ (P.windowTrackedHistories S regime within).certified _ Z ∧
        advance ≤ (Z.family.test 0).workingAnchor - (old.family.test 0).workingAnchor ∧
        Z.GrowthAt Q growth ∧ SelectedRateEstimates Z growth ∧ SelectedReplyEstimates Z ∧
        (ClockValuesAtMost old.family.threshold 0 → ClockValuesAtMost Z.family.threshold 0) ∧
        ∀ i, (Z.history i).answer = a' := by
  obtain ⟨Z, step, certified, anchor, grows, rates, estimates, clocks, _, stored⟩ :=
    calculationStep_atReservedAnswer_after_withRooms service backgrounds old held a'
      later shorter word jet taylor capped range payment advance
  exact ⟨Z, step, certified, anchor, grows, rates, estimates, clocks, stored⟩

/-- A bounded window continuation realizes the planned edge on the
chosen answer, at the same paths and joined contours as its parent.
It keeps the rate estimates of that reply with the realized edge.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1354`; `04-calculus.tex:46–77,95–158`. -/
theorem calculationStep_atReservedAnswer_withRates {bound : ℕ} {cap : Fin m → ℝ}
    (service : ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
      (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) {R Q : PacketRequest m n k b}
    (old : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply
      (P.windowTrackedHistories S regime within).rate R)
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    (a' : P.answers.Answer) (later : LaterRequestExtension R (P.answers.working a'))
    (shorter : R.backstep < (P.answers.working a').backstep)
    (word : [] ∈ (P.answers.working a').derivatives)
    (jet : (P.answers.working a').jetOrder ≤ bound) (taylor : (P.answers.working a').taylorOrder ≤ bound)
    (capped : ∀ j, (P.answers.working a').maximumJoinEpsilon j ≤ cap j)
    (range : ∀ i sign j z, z ∈ ((old.family.test i).geometry.room sign j).domain →
      (old.family.test i).ordinary.value z ∈ (P.answers.working a').ordinary.larger)
    (payment : PaysFiniteRequest Q (P.answers.working a')) :
    ∃ Z : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply
      (P.windowTrackedHistories S regime within).rate (P.answers.working a'),
      CalculationStep old Z ∧ (P.windowTrackedHistories S regime within).certified _ Z ∧
        Z.GrowthAt Q growth ∧ SelectedRateEstimates Z growth ∧ SelectedReplyEstimates Z ∧
        (ClockValuesAtMost old.family.threshold 0 → ClockValuesAtMost Z.family.threshold 0) ∧
        ∀ i, (Z.history i).answer = a' := by
  obtain ⟨Z, step, certified, _, grows, rates, estimates, clocks, stored⟩ :=
    calculationStep_atReservedAnswer_after service backgrounds old held a'
      later shorter word jet taylor capped range payment 0
  exact ⟨Z, step, certified, grows, rates, estimates, clocks, stored⟩

/-- A bounded window continuation realizes the planned edge on the
chosen answer, at the same paths and joined contours as its parent.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1354`; `04-calculus.tex:46–77,95–158`. -/
theorem calculationStep_atReservedAnswer {bound : ℕ} {cap : Fin m → ℝ}
    (service : ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
      (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) {R Q : PacketRequest m n k b}
    (old : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply
      (P.windowTrackedHistories S regime within).rate R)
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    (a' : P.answers.Answer) (later : LaterRequestExtension R (P.answers.working a'))
    (shorter : R.backstep < (P.answers.working a').backstep)
    (word : [] ∈ (P.answers.working a').derivatives)
    (jet : (P.answers.working a').jetOrder ≤ bound) (taylor : (P.answers.working a').taylorOrder ≤ bound)
    (capped : ∀ j, (P.answers.working a').maximumJoinEpsilon j ≤ cap j)
    (range : ∀ i sign j z, z ∈ ((old.family.test i).geometry.room sign j).domain →
      (old.family.test i).ordinary.value z ∈ (P.answers.working a').ordinary.larger)
    (payment : PaysFiniteRequest Q (P.answers.working a')) :
    ∃ Z : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply
      (P.windowTrackedHistories S regime within).rate (P.answers.working a'),
      CalculationStep old Z ∧ (P.windowTrackedHistories S regime within).certified _ Z ∧
        Z.GrowthAt Q growth ∧ ∀ i, (Z.history i).answer = a' := by
  obtain ⟨Z, step, certified, grows, _, _, _, stored⟩ :=
    calculationStep_atReservedAnswer_withRates service backgrounds old held a'
      later shorter word jet taylor capped range payment
  exact ⟨Z, step, certified, grows, stored⟩

#print axioms calculationStep_atReservedAnswer_after_withRooms
#print axioms calculationStep_atReservedAnswer_after
#print axioms calculationStep_atReservedAnswer_withRates
#print axioms calculationStep_atReservedAnswer

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
