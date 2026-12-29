import Hilbert16.CleanRoom.Calculus.AngularPreparedChargeReply
import Hilbert16.CleanRoom.Calculus.AngularNestedWindowGeometry
/-! # The prepared reply at a prescribed fresh contour

For an actual selected answer, read the chosen rays at its angle and
keep the held joins on the old paths. The selected reply takes the common
later working cut and retains its exact numerical source charges.
Source: 03-separation.tex:91–112,142–172,1211–1287,1335–1392;
04-calculus.tex:42–77,95–158,223–241.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.Separation
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {R : PacketRequest m n k b}

set_option maxHeartbeats 3700000 in
/-- The selected reply on nested rooms preserves its original cutoff
sources at the same later working cut. -/
theorem selected_window_successor_on_nested_vector_withRecording
    (P : PreparedScalarAnswers V.carrier C growth)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {availability : PacketAvailability C plan}
    {rate : ℝ}
    (a : P.Answer) (word : [] ∈ (P.working a).derivatives)
    (record : SelectedHistoryFamily availability rate (P.working a) → Prop)
    (register : PreparedWindowRecording P near a record)
    (old : SelectedHistoryFamily availability rate R)
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} (T : WindowTrackedPath V near old.family O box)
    (closedBefore : ∀ i j : Fin m, i ≤ j → j ∈ R.retainedJoins → i ∈ R.retainedJoins)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j)
    (angles : ∀ i j, j ∈ R.retainedJoins → angle j = (old.family.test i).geometry.epsilon j)
    {history weight power : ℝ} (history0 : 0 ≤ history) (low : 2 < power) (high : power ≤ V.power)
    (smaller : ∀ i j, j ∉ R.retainedJoins → 2 * angle j ≤ (old.family.test i).geometry.epsilon j)
    (side : ∀ i, (old.family.test i).geometry.sideWeight + 1 ≤ weight)
    (powers : ∀ i, power ≤ (old.family.test i).geometry.sidePower)
    (serve : WindowRaySamplesAtAngles V near (P.admission a) angle history weight old.family O box)
    {source join : ℝ}
    (precise : P.PreciseAtWithCutoffs a angle source join)
    {shift : ℝ} (delayed : history + 2 * (P.admission a).backstep + 3 ≤ shift) :
    ∃ (N : ℕ) (Z : SelectedHistoryFamily availability rate (P.working a)),
      let idx (i : ℕ) := i + N
      Z.Exact ∧ Z.StartFloor ∧ (old.reindexCofinal idx (tendsto_add_atTop_nat N)).Successor shift Z ∧
      (∀ i sign j, ((Z.family.test i).geometry.room sign j).domain ⊆
        ((old.family.test (idx i)).geometry.room sign j).domain) ∧
      ExpressionsKept old.family Z.family ∧ UniformGoodContourPhase Z.family ∧
      SelectedReplyEstimates Z ∧ (ClockValuesAtMost old.family.threshold 0 → ClockValuesAtMost Z.family.threshold 0) ∧
      WindowTrackedPath V near Z.family (O.reindex idx) box ∧ WindowTrackedFamily V near growth Z.family Z.evaluation ∧
      SelectedRateEstimates Z growth ∧ record Z ∧
      (∀ i, (Z.family.test i).geometry.sidePower = power ∧ (Z.family.test i).geometry.sideWeight = weight ∧
        (Z.family.test i).geometry.epsilon = angle) ∧
      (∃ t ∈ Z.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      source ≤ Z.bounds.sourcePrecision ∧ join ≤ Z.bounds.joinPrecision ∧
      (∀ q : PacketSourceIndex Z.bounds.toUniformPacketBounds, q.term.mechanism.joinIndex = none) := by
  dsimp only
  obtain ⟨N, B, seed, geometry, nested, controls⟩ :=
    selectedWindowGeometry_at_nestedVector (E := fun i => (old.evaluation i).flag)
      P a word T old.forward old.anchors_far held.lifts closedBefore angle angle0 angles
      history0 low.le high smaller side powers serve
  let tail := old.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)
  have tailHeld : WindowTrackedFamily V near growth tail.family tail.evaluation := held.reindex _
  have back : (P.admission a).backstep - R.backstep ≤ shift := by
    linarith [R.backstep_positive, (P.admission a).backstep_positive]
  obtain ⟨Z, exact, floor, successor, expressions, listed, phase, estimates, clock, tracked, keeps, anglesZ, insideZ, grows,
    answer, sourceLow, joinLow, charges⟩ :=
    selected_window_successor_with_cutoffs_withRecording P a record register tail tailHeld
      geometry low high delayed back (fun i => (controls i).1) precise
  exact ⟨N, Z, exact, floor, successor, fun i sign j => (insideZ i sign j).trans (nested i sign j), fun e used => expressions e used, phase.1, estimates, clock, tracked, keeps,
    grows, answer, fun i => ⟨(anglesZ i).1, (anglesZ i).2.1.trans (controls i).2,
      (anglesZ i).2.2.trans (controls i).1⟩, listed, sourceLow, joinLow, charges⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
