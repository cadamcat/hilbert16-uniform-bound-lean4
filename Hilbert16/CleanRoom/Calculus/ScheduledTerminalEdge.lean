import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ScheduledCutoffSuccessors
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalPhase
import Hilbert16.CleanRoom.Calculus.ScheduledWindowContinuation
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.SuccessorFamilies
/-! # A single scheduled step of terminal comparison

The displacement is chosen from the finite demand and its lead.
After the requested cap and the incoming strip are given, keep
the held angles and narrow all fresh ones. The selected family
stays on the same marked paths, with the same strip box.
Source: `03-separation.tex:91–112,142–172,1065–1166,1335–1354`,
`04-calculus.tex:34–77,223–241,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}
  {R W : PacketRequest m n k b} {P : ScheduledScalarData V.carrier C growth}

structure TerminalStripAt (V : ServedChart C) (near : Set (ComplexSpace n))
    (growth : PacketRequest m n k b → ℝ) (S : ControlledHistoryFamily D R) : Prop where
  exact : S.Exact
  certified : D.uniform_forward_anchors.certified R S
  clock : ClockValuesAtMost S.family.threshold 0
  tracked : WindowTrackedFamily V near growth S.family S.evaluation
  strip : ∃ (O : StripTests n b ℕ) (box : Set (ComplexSpace n)),
    WindowTrackedPath V near S.family O box ∧ box ⊆ R.ordinary.larger

structure TerminalStripStep (V : ServedChart C) (near : Set (ComplexSpace n))
    (growth : PacketRequest m n k b → ℝ) (old : ControlledHistoryFamily D R)
    (next : ControlledHistoryFamily D W) (N : ℕ) (shift : ℝ) (cap : Fin m → ℝ) : Prop where
  issued : TerminalStripAt V near growth next
  successor : (old.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)).Successor shift next
  rooms : ∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
    ((old.family.test (i + N)).geometry.room sign j).domain
  expressions : ExpressionsKept old.family next.family
  listed : ∃ t ∈ next.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor
  phase : UniformGoodContourPhase next.family
  estimates : SelectedReplyEstimates next
  rates : SelectedRateEstimates next growth
  angles : ∀ i j, (next.family.test i).geometry.epsilon j ≤ (old.family.test (i + N)).geometry.epsilon j
  fresh : ∀ i j, j ∉ R.retainedJoins → (next.family.test i).geometry.epsilon j ≤ cap j

set_option maxHeartbeats 3200000 in
theorem ScheduledPhaseSelection.advanceStrip {a : P.Answer} {ask : PacketRequest m n k b}
    (selected : ScheduledPhaseSelection P a ask) (same : ask.ordinary = (P.working a).ordinary)
    (closed : ∀ i j : Fin m, i ≤ j → j ∈ (P.working a).retainedJoins → i ∈ (P.working a).retainedJoins)
    (fixed : FixedWindowAdvance V near D P selected.answer) (lead : ℝ) :
    ∃ shift : ℝ, 0 ≤ shift ∧ (P.working selected.answer).backstep + lead ≤ shift ∧
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) →
      ∀ old : ControlledHistoryFamily D (P.working a), TerminalStripAt V near growth old →
      ∃ (N : ℕ) (next : ControlledHistoryFamily D (P.working selected.answer)),
        TerminalStripStep V near growth old next N shift cap := by
  obtain ⟨shift, shift0, past, advance⟩ := fixed lead
  refine ⟨shift, shift0, past, fun cap cap0 old ready => ?_⟩
  let eps := old.controls.epsilon
  have within (j) (_ : j ∈ (P.working a).retainedJoins) : eps j ≤ (P.working a).maximumJoinEpsilon j :=
    (old.controls.epsilon_fixed 0 j).symm.trans_le ((old.family.test 0).join_epsilon_guard j)
  obtain ⟨angle, bounds, kept, narrow⟩ := selected.exists_angles eps cap old.controls.epsilon_positive cap0 within
  obtain ⟨p, low, high, powers⟩ := ready.tracked.power
  obtain ⟨weight, above, serve⟩ := advance angle (fun j => (bounds j).1) (fun j => (bounds j).2)
    p (old.controls.sideWeight + 1) low high
  obtain ⟨O, box, tracked, contained⟩ := ready.strip
  have fit : box ⊆ (P.admission selected.answer).ordinary.larger := contained.trans (same ▸ selected.fit)
  obtain ⟨N, next, exact, moved, rooms, expressions, phase, estimates, clock, strips, held, rates,
    numeric, listed, _, _, _, certified⟩ :=
    serve selected.earlier_admission old ready.certified ready.tracked tracked fit closed
      (fun i j h => (kept j h).trans (old.controls.epsilon_fixed i j).symm)
      (fun i j h => (narrow j h).1.trans_eq (old.controls.epsilon_fixed i j).symm)
      (fun i => (add_le_add_left (old.controls.side_weight_bound i) 1).trans above)
      (fun i => (powers i).ge) ready.clock
  refine ⟨N, next, ⟨exact, certified, clock, held, _, box, strips, fit⟩, moved, rooms, expressions,
    listed, phase, estimates, rates, fun i j => ?_, fun i j h =>
      (congrFun (numeric i).2.2 j).trans_le (narrow j h).2⟩
  rw [(numeric i).2.2, old.controls.epsilon_fixed]
  by_cases used : j ∈ (P.working a).retainedJoins
  · exact (kept j used).le
  · exact (by linarith [(narrow j used).1, (bounds j).1] : angle j ≤ eps j)

#print axioms ScheduledPhaseSelection.advanceStrip

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
