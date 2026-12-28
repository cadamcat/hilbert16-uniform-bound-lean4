import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PreparedWindowAdmission
import Hilbert16.CleanRoom.Calculus.PreparedWindowTracking
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.Separation.SuccessorFamilies
/-! # Rate comparisons on the exact bounded starting family

The marked evaluations at the certified points may be read again with
only the rate and gap comparisons. The tests, working cuts, contours
and compact strip are the same.
Source: 03-separation.tex:91–112,142–172; 04-calculus.tex:46–77,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service} {W : PacketRequest m n k b} {ι : Type}

local notation "H" => (P.windowTrackedHistories service regime within)

set_option maxHeartbeats 4500000 in
/-- Certify the selected reply on its rate and gap comparisons, preserving its exact point reads. -/
private theorem certify_window_point_family
    (a : P.answers.Answer) (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    {ψ : ℕ → ℕ} {i : ℕ → ι} {z : ℕ → ℂ} {sign : Bool} {j : Fin m}
    {B : ControlledPacketTests F b (P.answers.working a) ℕ} {E : ∀ q, PacketEvaluation C (B.test q)}
    {K : Blueprint.ComplexPathLiftControl} {G : RateThreshold m} {side : ℝ} {liftRoom : Set (ComplexSpace n)}
    (liftFits : liftRoom ⊆ near) (tracked : WindowTrackedFamily V liftRoom growth B E)
    (forward : B.UniformClockFreeThresholds)
    (anchors : Tendsto (fun q => (B.test q).workingAnchor) atTop atTop)
    (rate : ∀ q l u, (B.test q).geometry.commonStart < u → (B.test q).path.referenceLog l u ≤ 2 * (B.test q).path.rate l u)
    (control : WithinControls B K G side)
    (read : ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (marks (i (ψ q))) (B.test q) (E q) sign j (z (ψ q)))
    (geometry : ∀ q, (B.test q).geometry.epsilon = (P.answers.working a).maximumJoinEpsilon ∧ (B.test q).geometry.sidePower = V.power) :
    let R := P.answers.working a
    ∃ S : SelectedHistoryFamily (H).supply (H).rate R,
      (H).certified R S ∧ S.Exact ∧ S.bounds.threshold.ClockFree ∧ (∀ q, (S.history q).answer = a) ∧
      (∀ Q : PacketRequest m n k b, Q.Refines R → S.GrowthAt Q growth) ∧
      ClockValuesAtMost S.family.threshold 0 ∧
      (∀ i, (S.family.test i).geometry.epsilon = R.maximumJoinEpsilon ∧
        (S.family.test i).geometry.sideWeight ≤ side ∧ V.power ≤ (S.family.test i).geometry.sidePower) ∧
      (∃ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
        WindowTrackedPath V near S.family strip box ∧ box ⊆ liftRoom) ∧
      (∃ buffer : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
      (∀ q, (S.family.test q).workingAnchor = (B.test q).workingAnchor) ∧
      ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (marks (i (ψ q)))
        (S.family.test q) (S.evaluation q) sign j (z (ψ q)) := by
  obtain ⟨E', bounds, traced, lifts, boundRates⟩ := tracked.exists_evaluation_on_rates P.answers a
  let B' := RateFamily.rateFamily B
  have rates : B'.threshold.ClockFree := (RateFamily.rates (A := B) (fun e he => ⟨e, he, rfl⟩)).clockFree
  have forward' : B'.UniformClockFreeThresholds := by
    intro threshold clock names back before
    exact forward threshold clock (RateFamily.listed names) back before
  obtain ⟨controls⟩ := familyControls_of_angular traced.angular
  have trackedNear := traced.mono liftFits
  obtain ⟨strip, box, trackedStrip⟩ := traced.trackedWindow
  let S := selectWindowTracked service regime within a bounds trackedNear forward'
    (fun e he => Or.inl (rates e he)) controls anchors rate
  have grows (Q : PacketRequest m n k b) (refines : Q.Refines (P.answers.working a)) :
      S.GrowthAt Q growth :=
    selectWindowTracked_growth (S := service) (regime := regime) (within := within) a bounds trackedNear
      forward' (fun e he => Or.inl (rates e he)) controls anchors rate refines
  have exactS : S.Exact := by
    intro q
    exact ⟨bounds.reindex (fun (_ : Unit) => q), rfl⟩
  refine ⟨S, ⟨a, rfl, trackedNear⟩, exactS, boundRates.clockFree, fun _ => rfl, grows, clockValuesAtMost_of_clockFree rates 0,
    fun q => ⟨(geometry q).1, (control.2.2.2.2 q).2.2, (geometry q).2.ge⟩,
    ⟨strip, box, { trackedStrip with inside := trackedStrip.inside.trans liftFits }, trackedStrip.inside⟩, ⟨K.bufferPower, fun q => (control.2.2.2.2 q).2.1⟩, fun _ => rfl, fun q => ?_⟩
  obtain ⟨input, mark, rates, logs, where', error, second⟩ := read q
  exact ⟨input, (lifts q).trans mark, rates, logs, where', error, second⟩

set_option maxHeartbeats 4500000 in
/-- The point lift with prescribed leads supplies the working seed at the stored
answer, with its exact contours, marks and certified rate and gap
comparisons. The data are those of this finite calculation node.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:46–77,223–241`. -/
theorem exists_exact_window_working_seed_along_on_answer
    (a : P.answers.Answer) (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (side width : ℝ) {liftRoom : Set (ComplexSpace n)} (liftFits : liftRoom ⊆ near)
    (lift : WindowTrackedPointsAlongWithGeometry P liftRoom a A marks side width) :
    let R := P.answers.working a
    ∀ (Lc : ℕ → ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
      (∀ r, ∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max (Lc r) 0) ≤ (z q).re) →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : SelectedHistoryFamily (H).supply (H).rate R), StrictMono ψ ∧
        (H).certified R S ∧ S.Exact ∧ S.bounds.threshold.ClockFree ∧ (∀ q, (S.history q).answer = a) ∧
        (∀ Q : PacketRequest m n k b, Q.Refines R → S.GrowthAt Q growth) ∧
        ClockValuesAtMost S.family.threshold 0 ∧
        (∀ i, (S.family.test i).geometry.epsilon = R.maximumJoinEpsilon ∧
          (S.family.test i).geometry.sideWeight ≤ side ∧ V.power ≤ (S.family.test i).geometry.sidePower) ∧
        (∃ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
          WindowTrackedPath V near S.family strip box ∧ box ⊆ liftRoom) ∧
        (∃ buffer : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
        (∀ q, (S.family.test q).workingAnchor - R.backstep + Lc q ≤ (z (ψ q)).re) ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (marks (i (ψ q)))
          (S.family.test q) (S.evaluation q) sign j (z (ψ q)) := by
  dsimp only
  intro Lc sign j i z room height sideZ past levels
  obtain ⟨K, G, points⟩ := lift
  obtain ⟨ψ, B, E, _, _, mono, tracked, forward, _, anchors, rate, control, _, _, behind, read, geometry⟩ :=
    points Lc sign j i z room height sideZ past levels
  obtain ⟨S, cert, exactS, rateBounds, answer, grows, clock, shape, strip, buffer, same, points⟩ :=
    certify_window_point_family (within := within) a A marks liftFits tracked forward anchors rate control read geometry
  exact ⟨ψ, S, mono, cert, exactS, rateBounds, answer, grows, clock, shape, strip, buffer,
    fun q => (same q).symm ▸ behind q, points⟩

/-- The selected working seed with prescribed leads. -/
theorem exists_window_working_seed_along_on_answer
    (a : P.answers.Answer) (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (side width : ℝ) {liftRoom : Set (ComplexSpace n)} (liftFits : liftRoom ⊆ near)
    (lift : WindowTrackedPointsAlongWithGeometry P liftRoom a A marks side width) :
    let R := P.answers.working a
    ∀ (Lc : ℕ → ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
      (∀ r, ∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max (Lc r) 0) ≤ (z q).re) →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : SelectedHistoryFamily (H).supply (H).rate R), StrictMono ψ ∧
        (H).certified R S ∧ (∀ q, (S.history q).answer = a) ∧
        (∀ Q : PacketRequest m n k b, Q.Refines R → S.GrowthAt Q growth) ∧
        ClockValuesAtMost S.family.threshold 0 ∧
        (∀ i, (S.family.test i).geometry.epsilon = R.maximumJoinEpsilon ∧
          (S.family.test i).geometry.sideWeight ≤ side ∧ V.power ≤ (S.family.test i).geometry.sidePower) ∧
        (∃ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
          WindowTrackedPath V near S.family strip box ∧ box ⊆ liftRoom) ∧
        (∃ buffer : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
        (∀ q, (S.family.test q).workingAnchor - R.backstep + Lc q ≤ (z (ψ q)).re) ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (marks (i (ψ q)))
          (S.family.test q) (S.evaluation q) sign j (z (ψ q)) := by
  dsimp only
  intro Lc sign j i z room height sideZ past levels
  obtain ⟨ψ, S, mono, cert, _, _, answer, grows, clock, shape, strip, buffer, behind, read⟩ :=
    exists_exact_window_working_seed_along_on_answer (within := within) a A marks side width liftFits lift
      Lc sign j i z room height sideZ past levels
  exact ⟨ψ, S, mono, cert, answer, grows, clock, shape, strip, buffer, behind, read⟩

set_option maxHeartbeats 4500000 in
/-- The stored answer has one certified seed with distances from its
working anchors tending to infinity along the selected points.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:46–77,223–241`. -/
theorem exists_exact_receding_window_working_seed_on_answer
    (a : P.answers.Answer) (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (side width : ℝ) {liftRoom : Set (ComplexSpace n)} (liftFits : liftRoom ⊆ near)
    (lift : WindowTrackedPointsAlongWithGeometry P liftRoom a A marks side width) :
    let R := P.answers.working a
    ∀ (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
      (Tendsto (fun q => (z q).re - ((A.test (i q)).workingAnchor - W.backstep)) atTop atTop) →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : SelectedHistoryFamily (H).supply (H).rate R), StrictMono ψ ∧
        (H).certified R S ∧ S.Exact ∧ S.bounds.threshold.ClockFree ∧ (∀ q, (S.history q).answer = a) ∧
        (∀ Q : PacketRequest m n k b, Q.Refines R → S.GrowthAt Q growth) ∧
        ClockValuesAtMost S.family.threshold 0 ∧
        (∀ i, (S.family.test i).geometry.epsilon = R.maximumJoinEpsilon ∧
          (S.family.test i).geometry.sideWeight ≤ side ∧ V.power ≤ (S.family.test i).geometry.sidePower) ∧
        (∃ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
          WindowTrackedPath V near S.family strip box ∧ box ⊆ liftRoom) ∧
        (∃ buffer : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
        (Tendsto (fun q => (z (ψ q)).re - (S.family.test q).workingAnchor) atTop atTop) ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (marks (i (ψ q)))
          (S.family.test q) (S.evaluation q) sign j (z (ψ q)) := by
  dsimp only
  intro sign j i z room height sideZ recedes levels
  have enough (r : ℕ) : ∀ᶠ q in atTop,
      (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max (r : ℝ) 0) ≤ (z q).re := by
    filter_upwards [recedes.eventually_ge_atTop (width + 2 * max (r : ℝ) 0)] with q far
    linarith
  obtain ⟨ψ, S, mono, cert, exactS, rateBounds, answer, grows, clock, shape, strip, buffer, behind, read⟩ :=
    exists_exact_window_working_seed_along_on_answer (within := within) a A marks side width liftFits lift
      (fun q => (q : ℝ)) sign j i z room height sideZ enough levels
  refine ⟨ψ, S, mono, cert, exactS, rateBounds, answer, grows, clock, shape, strip, buffer, ?_, read⟩
  apply tendsto_atTop_mono (f := fun q : ℕ => (q : ℝ) + (-(P.answers.working a).backstep))
  · intro q
    linarith [behind q]
  · exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- The selected working seed on a receding sequence. -/
theorem exists_receding_window_working_seed_on_answer
    (a : P.answers.Answer) (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (side width : ℝ) {liftRoom : Set (ComplexSpace n)} (liftFits : liftRoom ⊆ near)
    (lift : WindowTrackedPointsAlongWithGeometry P liftRoom a A marks side width) :
    let R := P.answers.working a
    ∀ (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
      (Tendsto (fun q => (z q).re - ((A.test (i q)).workingAnchor - W.backstep)) atTop atTop) →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : SelectedHistoryFamily (H).supply (H).rate R), StrictMono ψ ∧
        (H).certified R S ∧ (∀ q, (S.history q).answer = a) ∧
        (∀ Q : PacketRequest m n k b, Q.Refines R → S.GrowthAt Q growth) ∧
        ClockValuesAtMost S.family.threshold 0 ∧
        (∀ i, (S.family.test i).geometry.epsilon = R.maximumJoinEpsilon ∧
          (S.family.test i).geometry.sideWeight ≤ side ∧ V.power ≤ (S.family.test i).geometry.sidePower) ∧
        (∃ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
          WindowTrackedPath V near S.family strip box ∧ box ⊆ liftRoom) ∧
        (∃ buffer : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
        (Tendsto (fun q => (z (ψ q)).re - (S.family.test q).workingAnchor) atTop atTop) ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (marks (i (ψ q)))
          (S.family.test q) (S.evaluation q) sign j (z (ψ q)) := by
  dsimp only
  intro sign j i z room height sideZ recedes levels
  obtain ⟨ψ, S, mono, cert, _, _, answer, grows, clock, shape, strip, buffer, behind, read⟩ :=
    exists_exact_receding_window_working_seed_on_answer (within := within) a A marks side width liftFits lift
      sign j i z room height sideZ recedes levels
  exact ⟨ψ, S, mono, cert, answer, grows, clock, shape, strip, buffer, behind, read⟩

set_option maxHeartbeats 4500000 in
/-- The selected point lift supplies the working seed at the stored
answer, with its exact contours, marks and certified rate and gap
comparisons. The data are those of this finite calculation node.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:46–77,223–241`. -/
theorem exists_window_working_seed_on_answer
    (a : P.answers.Answer) (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (side width : ℝ) {liftRoom : Set (ComplexSpace n)} (liftFits : liftRoom ⊆ near)
    (lift : WindowTrackedPointsAtWithGeometry P liftRoom a A marks side width) :
    let R := P.answers.working a
    ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
      (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max Lc 0) ≤ (z q).re) →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : SelectedHistoryFamily (H).supply (H).rate R), StrictMono ψ ∧
        (H).certified R S ∧ (∀ q, (S.history q).answer = a) ∧
        (∀ Q : PacketRequest m n k b, Q.Refines R → S.GrowthAt Q growth) ∧
        ClockValuesAtMost S.family.threshold 0 ∧
        (∀ i, (S.family.test i).geometry.epsilon = R.maximumJoinEpsilon ∧
          (S.family.test i).geometry.sideWeight ≤ side ∧ V.power ≤ (S.family.test i).geometry.sidePower) ∧
        (∃ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
          WindowTrackedPath V near S.family strip box ∧ box ⊆ liftRoom) ∧
        (∃ buffer : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
        (∀ q, (S.family.test q).workingAnchor - R.backstep + Lc ≤ (z (ψ q)).re) ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (marks (i (ψ q)))
          (S.family.test q) (S.evaluation q) sign j (z (ψ q)) := by
  dsimp only
  intro Lc sign j i z room height sideZ past levels
  obtain ⟨K, G, points⟩ := lift
  obtain ⟨ψ, B, E, _, _, mono, tracked, forward, _, anchors, rate, control, _, _, behind, read, geometry⟩ :=
    points Lc sign j i z room height sideZ past levels
  obtain ⟨S, cert, _, _, answer, grows, clock, shape, strip, buffer, same, points⟩ :=
    certify_window_point_family (within := within) a A marks liftFits tracked forward anchors rate control read geometry
  exact ⟨ψ, S, mono, cert, answer, grows, clock, shape, strip, buffer,
    fun q => (same q).symm ▸ behind q, points⟩

set_option maxHeartbeats 4500000 in
/-- The selected point lift supplies the working seed with its exact
contours and marks and a rate-only threshold. -/
theorem exists_window_working_seed (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (a : P.answers.Answer) (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (side width : ℝ) {liftRoom : Set (ComplexSpace n)} (liftFits : liftRoom ⊆ near)
    (lift : WindowTrackedPointsAtWithGeometry P liftRoom a A marks side width) :
    let D := (H).datum regime later targets probes order coherence
    let R := P.answers.working a
    ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
      (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max Lc 0) ≤ (z q).re) →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R), StrictMono ψ ∧
        D.uniform_forward_anchors.certified R S ∧ ClockValuesAtMost S.family.threshold 0 ∧
        (∀ i, (S.family.test i).geometry.epsilon = R.maximumJoinEpsilon ∧
          (S.family.test i).geometry.sideWeight ≤ side ∧ V.power ≤ (S.family.test i).geometry.sidePower) ∧
        (∃ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
          WindowTrackedPath V near S.family strip box ∧ box ⊆ liftRoom) ∧
        (∃ buffer : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
        (∀ q, (S.family.test q).workingAnchor - R.backstep + Lc ≤ (z (ψ q)).re) ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (marks (i (ψ q)))
          (S.family.test q) (S.evaluation q) sign j (z (ψ q)) := by
  dsimp only
  intro Lc sign j i z room height sideZ past levels
  obtain ⟨ψ, S, mono, cert, _, _, clock, shape, strip, buffer, behind, read⟩ :=
    exists_window_working_seed_on_answer (within := within) a A marks side width liftFits lift
      Lc sign j i z room height sideZ past levels
  exact ⟨ψ, S, mono, cert, clock, shape, strip, buffer, behind, read⟩

#print axioms exists_exact_receding_window_working_seed_on_answer
#print axioms exists_exact_window_working_seed_along_on_answer
#print axioms exists_receding_window_working_seed_on_answer
#print axioms exists_window_working_seed_along_on_answer
#print axioms exists_window_working_seed_on_answer
#print axioms exists_window_working_seed

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
