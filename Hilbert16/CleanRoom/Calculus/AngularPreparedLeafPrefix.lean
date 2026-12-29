import Hilbert16.CleanRoom.Calculus.AngularScheduledWindowFit
import Hilbert16.CleanRoom.Calculus.AngularPreparedLeafAdvance
import Hilbert16.CleanRoom.Calculus.AngularPreparedLeafRoot
import Hilbert16.CleanRoom.Calculus.AngularSelectedDonorRead
/-! # The prepared prefix of a first-negative exponent

Choose the finite separation calculation on the actual scalar answers.
Every step then follows the same marked input paths, after a cofinal
restriction. Source: 03-separation.tex:1053–1115,1211–1265,1335–1354;
04-calculus.tex:504–534.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 6000000 in
/-- The measured prefix uses the already scheduled replies up to its
selected band. Its angles and leads precede the family. -/
theorem exists_workingPrefix_of_recordedSchedule
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth)
    (tails : TrackedCertificatesOnTails V near D growth) (regime : PacketRegimeWitness C)
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0)
    (seed : P.Answer) (ν : Retest.FlagExponent m)
    (positive : C.tree.array.IsPositive)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (joinless : (P.working seed).retainedJoins = ∅)
    (extra : Fin m → ℝ) (extra0 : ∀ j, 0 < extra j) (seedSide power : ℝ)
    (low : 2 < power) (high : power ≤ V.power) {p : Fin m} {parent : P.Answer}
    (schedule : PreparedFinitePrefixSchedule P seed (exponentCoordinates m ν) p parent)
    (recorded : ∀ a ∈ schedule.answers, [] ∈ (P.working a).derivatives → RecordedCutoffContinuation V near D P a) :
    let R := P.working seed
    let ell := exponentCoordinates m ν
    ∃ (shift clock weight : ℝ) (angle : Fin m → ℝ),
      0 ≤ shift ∧ 0 ≤ clock ∧ (∀ j, 0 < angle j ∧ angle j ≤ (P.working parent).maximumJoinEpsilon j) ∧
      (P.working parent).retainedJoins = Finset.univ.filter (· < p) ∧
      (P.working parent).ordinary.larger = R.ordinary.larger ∧
      ∀ S : ControlledHistoryFamily D R,
        D.uniform_forward_anchors.certified R S →
        WindowTrackedFamily V near growth S.family S.evaluation →
        PreparedWindowSeedControls V near S.family seedSide → ClockValuesAtMost S.family.threshold 0 →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell),
          WindowWorkingPrefixWithCharges V near growth R.ordinary (P.working parent) clock weight power 0 angle Q ∧
          CofinalRoomAdvance S Q.source N shift := by
  classical
  dsimp only
  let R := P.working seed
  let ell := exponentCoordinates m ν
  induction schedule with
  | first root =>
    obtain ⟨shift, weight, angle, shift0, angles, joins, room, enter⟩ :=
      exists_workingRoot_of_recordedSelection V near D P cutoffs seed ell joinless root
        (recorded root.answer (by simp [PreparedFinitePrefixSchedule.answers]) root.phase) extra extra0 seedSide power low high
    refine ⟨shift, 0, weight, angle, shift0, le_rfl, angles, ?_, room, enter⟩
    rw [joins]
    ext j
    simp [Fin.lt_def, C.firstBand_zero]
  | @advance j parent hp prefixSchedule siblings along ih =>
    have prior (a : P.Answer) (used : a ∈ prefixSchedule.answers) (word : [] ∈ (P.working a).derivatives) :
        RecordedCutoffContinuation V near D P a :=
      recorded a (by simp only [PreparedFinitePrefixSchedule.answers, Finset.mem_insert, Finset.mem_union]; exact Or.inr (Or.inl used)) word
    obtain ⟨shift, clock, weight, eps, shift0, clock0, angles, joins, room, enter⟩ := ih prior
    obtain ⟨next, later, clock', weight', angle, later0, clock'0, bounds, joins', room', selected, advance⟩ :=
      exists_workingAdvance_of_recordedSelections V near D P tails regime cutoffs parent j ell hp R.ordinary
        (by rw [room]) eps extra (fun l => (angles l).1) extra0 (fun l _ => (angles l).2) joins
        clock weight power clock0 low high siblings along
        (fun c hc => recorded (siblings c hc).answer (by
          simp only [PreparedFinitePrefixSchedule.answers, Finset.mem_insert, Finset.mem_union]
          exact Or.inr (Or.inr (PreparedFinitePrefixSchedule.sibling_mem j parent ell siblings hc))) (siblings c hc).phase)
        (recorded along.answer (by simp [PreparedFinitePrefixSchedule.answers]) along.phase)
        (fun c hc => earlier_zeroSubtree_of_firstNegative positive negative j c hc.2)
    subst next
    refine ⟨shift + later, clock', weight', angle, add_nonneg shift0 later0, clock'0,
      bounds, joins', room'.trans room, ?_⟩
    intro S certified tracked controls rates
    obtain ⟨N, Q, prepared, reached⟩ := enter S certified tracked controls rates
    obtain ⟨M, Q', settled, moved⟩ := advance Q prepared
    exact ⟨M + N, Q', settled, reached.trans moved⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
