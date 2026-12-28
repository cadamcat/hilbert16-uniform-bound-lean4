import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedPoints
import Hilbert16.CleanRoom.Calculus.CertifiedFrameDatum
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.Separation.SuccessorFamilies
/-! # The histories of bounded tracked families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C}
  {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

namespace OwnAnswers

/-- The same path states, with certification of a family given by its
common bounded strip and its tracked members.
Source: `03-separation.tex:91–112,1211–1287,1335–1374`, `04-calculus.tex:46–77`. -/
def windowTrackedHistories (P : OwnAnswers V growth) (S : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : P.FirstRoomsIn S) : P.Histories :=
  { P.trackedHistories S regime within with
    certified := fun R B => ∃ (a : P.answers.Answer) (_ : P.answers.working a = R),
      WindowTrackedFamily V near growth B.family B.evaluation
    certified_background := by
      rintro _ _ ⟨a, rfl, _⟩
      exact P.answers.background a
    certified_background_later := by
      rintro _ _ ⟨a, rfl, _⟩ Q later _ fit
      exact P.answers.later_background a later fit
    certified_growth := fun _ _ held L ext => by
      obtain ⟨_, _, tracked⟩ := held
      exact tracked.labels L ext.refines }

variable {P : OwnAnswers V growth} {S : RoomService V near} {regime : PacketRegimeWitness C₀}
  {within : P.FirstRoomsIn S}

/-- A bounded family selects the existing history state of each of its
own members, with the same evaluation and derivative bounds. -/
def selectWindowTracked (S : RoomService V near) (regime : PacketRegimeWitness C₀) (within : P.FirstRoomsIn S)
    (a : P.answers.Answer) {A : ControlledPacketTests F b (P.answers.working a) ℕ} {E : ∀ q, PacketEvaluation C (A.test q)}
    (bounds : DifferentiatedPacketBounds A E) (held : WindowTrackedFamily V near growth A E)
    (forward : A.UniformClockFreeThresholds)
    (split : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor)
    (controls : UniformFamilyControls A) (far : Tendsto (fun q => (A.test q).workingAnchor) atTop atTop)
    (rate : ∀ q (i : Fin m) (u : ℝ), (A.test q).geometry.commonStart < u →
      (A.test q).path.referenceLog i u ≤ 2 * (A.test q).path.rate i u) :
    SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply (P.windowTrackedHistories S regime within).rate
      (P.answers.working a) where
  family := A
  evaluation := E
  bounds := bounds
  history q :=
    (⟨a, A.reindex (fun _ => q), fun _ => E q, bounds.reindex (fun _ => q),
      (held.member q).members⟩ : TrackedState near P.answers)
  request := fun _ => rfl
  tests := fun _ => HEq.rfl
  lifts := fun _ => rfl
  forward := forward
  clock_split := split
  controls := controls
  anchors_far := far
  rate := rate

theorem selectWindowTracked_growth (a : P.answers.Answer) {A : ControlledPacketTests F b (P.answers.working a) ℕ}
    {E : ∀ q, PacketEvaluation C (A.test q)} (bounds : DifferentiatedPacketBounds A E)
    (held : WindowTrackedFamily V near growth A E) (forward : A.UniformClockFreeThresholds)
    (split : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor)
    (controls : UniformFamilyControls A) (far : Tendsto (fun q => (A.test q).workingAnchor) atTop atTop)
    (rate : ∀ q (i : Fin m) (u : ℝ), (A.test q).geometry.commonStart < u →
      (A.test q).path.referenceLog i u ≤ 2 * (A.test q).path.rate i u) {R : PacketRequest m n k b}
    (refines : R.Refines (P.answers.working a)) :
    (selectWindowTracked S regime within a bounds held forward split controls far rate).GrowthAt R growth := fun L ext =>
  ⟨held.labels L (ext.refines.trans refines), fun q => (held.member q).labels L (ext.refines.trans refines)⟩

end OwnAnswers

/-- The cofinal bounded tests at one fixed native answer, with both
individual tracking and the original numerical calibration.
Source: `03-separation.tex:91–112,1211–1299,1335–1392`; `04-calculus.tex:46–77,695–817`. -/
def WindowTrackedPointsAt (P : OwnAnswers V growth) (near : Set (ComplexSpace n)) (a : P.answers.Answer)
    {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
    (lift : ι → Bool → Fin m → Tag) (side Dfix : ℝ) : Prop :=
  ∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m),
  ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) → (∀ q, 0 ≤ signedHeight sign (z q)) →
    (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
    (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (Dfix + 2 * max Lc 0) ≤ (z q).re) →
    (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
    ∃ (ψ : ℕ → ℕ) (B : ControlledPacketTests F b (P.answers.working a) ℕ) (E : ∀ q, PacketEvaluation C (B.test q))
      (_ : DifferentiatedPacketBounds B E) (_ : UniformFamilyControls B), StrictMono ψ ∧
      WindowTrackedFamily V near growth B E ∧ B.UniformClockFreeThresholds ∧
      (∀ e ∈ B.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor) ∧
      Tendsto (fun q => (B.test q).workingAnchor) atTop atTop ∧
      (∀ q (l : Fin m) (u : ℝ), (B.test q).geometry.commonStart < u →
        (B.test q).path.referenceLog l u ≤ 2 * (B.test q).path.rate l u) ∧
      WithinControls B K H side ∧
      BoundedTestStrips B.test ∧
      (∀ q, CertifiedPathWindow (A.test (i (ψ q))) (B.test q)) ∧
      (∀ q, (B.test q).workingAnchor - (P.answers.working a).backstep + Lc ≤ (z (ψ q)).re) ∧
      ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (B.test q) (E q) sign j (z (ψ q))

/-- The cofinal points retain the exact angle and side power of the
served working answer through its ordinary and angular recuts. -/
def WindowTrackedPointsAtWithGeometry (P : OwnAnswers V growth) (near : Set (ComplexSpace n)) (a : P.answers.Answer)
    {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
    (lift : ι → Bool → Fin m → Tag) (side Dfix : ℝ) : Prop :=
  ∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m),
  ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) → (∀ q, 0 ≤ signedHeight sign (z q)) →
    (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
    (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (Dfix + 2 * max Lc 0) ≤ (z q).re) →
    (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
    ∃ (ψ : ℕ → ℕ) (B : ControlledPacketTests F b (P.answers.working a) ℕ) (E : ∀ q, PacketEvaluation C (B.test q))
      (_ : DifferentiatedPacketBounds B E) (_ : UniformFamilyControls B), StrictMono ψ ∧
      WindowTrackedFamily V near growth B E ∧ B.UniformClockFreeThresholds ∧
      (∀ e ∈ B.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor) ∧
      Tendsto (fun q => (B.test q).workingAnchor) atTop atTop ∧
      (∀ q (l : Fin m) (u : ℝ), (B.test q).geometry.commonStart < u →
        (B.test q).path.referenceLog l u ≤ 2 * (B.test q).path.rate l u) ∧
      WithinControls B K H side ∧
      BoundedTestStrips B.test ∧
      (∀ q, CertifiedPathWindow (A.test (i (ψ q))) (B.test q)) ∧
      (∀ q, (B.test q).workingAnchor - (P.answers.working a).backstep + Lc ≤ (z (ψ q)).re) ∧
      (∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (B.test q) (E q) sign j (z (ψ q))) ∧
      ∀ q, (B.test q).geometry.epsilon = (P.answers.working a).maximumJoinEpsilon ∧
        (B.test q).geometry.sidePower = V.power

/-- The selected points in one served family pay prescribed leads along their subsequence.
The distance from each original cut eventually suffices for every lead in the sequence. -/
def WindowTrackedPointsAlongWithGeometry (P : OwnAnswers V growth) (near : Set (ComplexSpace n)) (a : P.answers.Answer)
    {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
    (lift : ι → Bool → Fin m → Tag) (side Dfix : ℝ) : Prop :=
  ∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m),
  ∀ (Lc : ℕ → ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) → (∀ q, 0 ≤ signedHeight sign (z q)) →
    (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
    (∀ r, ∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (Dfix + 2 * max (Lc r) 0) ≤ (z q).re) →
    (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
    ∃ (ψ : ℕ → ℕ) (B : ControlledPacketTests F b (P.answers.working a) ℕ) (E : ∀ q, PacketEvaluation C (B.test q))
      (_ : DifferentiatedPacketBounds B E) (_ : UniformFamilyControls B), StrictMono ψ ∧
      WindowTrackedFamily V near growth B E ∧ B.UniformClockFreeThresholds ∧
      (∀ e ∈ B.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor) ∧
      Tendsto (fun q => (B.test q).workingAnchor) atTop atTop ∧
      (∀ q (l : Fin m) (u : ℝ), (B.test q).geometry.commonStart < u →
        (B.test q).path.referenceLog l u ≤ 2 * (B.test q).path.rate l u) ∧
      WithinControls B K H side ∧
      BoundedTestStrips B.test ∧
      (∀ q, CertifiedPathWindow (A.test (i (ψ q))) (B.test q)) ∧
      (∀ q, (B.test q).workingAnchor - (P.answers.working a).backstep + Lc q ≤ (z (ψ q)).re) ∧
      (∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (B.test q) (E q) sign j (z (ψ q))) ∧
      ∀ q, (B.test q).geometry.epsilon = (P.answers.working a).maximumJoinEpsilon ∧
        (B.test q).geometry.sidePower = V.power

theorem WindowTrackedPointsAlongWithGeometry.fixed (P : OwnAnswers V growth)
    {near : Set (ComplexSpace n)} {a : P.answers.Answer}
    {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    {lift : ι → Bool → Fin m → Tag} {side width : ℝ}
    (held : WindowTrackedPointsAlongWithGeometry P near a A lift side width) :
    WindowTrackedPointsAtWithGeometry P near a A lift side width := by
  obtain ⟨K, H, points⟩ := held
  exact ⟨K, H, fun Lc sign j i z room height below past far =>
    points (fun _ => Lc) sign j i z room height below (fun _ => past) far⟩

theorem WindowTrackedPointsAtWithGeometry.forget (P : OwnAnswers V growth)
    {near : Set (ComplexSpace n)} {a : P.answers.Answer}
    {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    {lift : ι → Bool → Fin m → Tag} {side lead : ℝ}
    (held : WindowTrackedPointsAtWithGeometry P near a A lift side lead) :
    WindowTrackedPointsAt P near a A lift side lead := by
  obtain ⟨K, H, points⟩ := held
  refine ⟨K, H, fun Lc sign j i z room height below past far => ?_⟩
  obtain ⟨ψ, B, E, bounds, controls, mono, tracked, forward, split, anchors, rate, within, strip, windows,
    behind, read, _⟩ := points Lc sign j i z room height below past far
  exact ⟨ψ, B, E, bounds, controls, mono, tracked, forward, split, anchors, rate, within, strip, windows, behind, read⟩

/-- The selected tracked lift at one working answer. The input has window
smallness and the selected output has a bounded ordinary strip.
Source: `03-separation.tex:91–112,1211–1299,1335–1392`, `04-calculus.tex:46–77,695–817`. -/
def WindowTrackedLiftThrough (P : OwnAnswers V growth) (near : Set (ComplexSpace n)) (a : P.answers.Answer) : Prop :=
  ∃ (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (Dfix : ℝ), (∀ j, 0 < θ j) ∧
    ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
      (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ (P.answers.working a).ordinary.smaller →
    ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag) (controls : FamilyControls m),
      A.WithinWindowControls controls → V.carrier.Carries A → (∀ i, lift i = V.mark (A.test i).path.freeLog) →
      WindowTrackedPointsAt P near a A lift side Dfix

/-- The selected lift preserves the served answer's exact angles and side power. -/
def WindowTrackedLiftThroughWithGeometry (P : OwnAnswers V growth) (near : Set (ComplexSpace n)) (a : P.answers.Answer) : Prop :=
  ∃ (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (Dfix : ℝ), (∀ j, 0 < θ j) ∧
    ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
      (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ (P.answers.working a).ordinary.smaller →
    ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag) (controls : FamilyControls m),
      A.WithinWindowControls controls → V.carrier.Carries A → (∀ i, lift i = V.mark (A.test i).path.freeLog) →
      WindowTrackedPointsAtWithGeometry P near a A lift side Dfix

/-- The selected lift reads prescribed leads along the subsequence within
the exact geometry of its working answer. -/
def WindowTrackedLiftAlongWithGeometry (P : OwnAnswers V growth) (near : Set (ComplexSpace n)) (a : P.answers.Answer) : Prop :=
  ∃ (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (Dfix : ℝ), (∀ j, 0 < θ j) ∧
    ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
      (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ (P.answers.working a).ordinary.smaller →
    ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag) (controls : FamilyControls m),
      A.WithinWindowControls controls → V.carrier.Carries A → (∀ i, lift i = V.mark (A.test i).path.freeLog) →
      WindowTrackedPointsAlongWithGeometry P near a A lift side Dfix

theorem WindowTrackedLiftAlongWithGeometry.fixed (P : OwnAnswers V growth)
    (near : Set (ComplexSpace n)) (a : P.answers.Answer)
    (held : WindowTrackedLiftAlongWithGeometry P near a) : WindowTrackedLiftThroughWithGeometry P near a := by
  obtain ⟨jets, side, θ, width, positive, lift⟩ := held
  exact ⟨jets, side, θ, width, positive, fun W jet taylor weight angles room ι A marks controls how carries same =>
    WindowTrackedPointsAlongWithGeometry.fixed P (lift W jet taylor weight angles room ι A marks controls how carries same)⟩

theorem WindowTrackedLiftThroughWithGeometry.forget (P : OwnAnswers V growth)
    (near : Set (ComplexSpace n)) (a : P.answers.Answer)
    (held : WindowTrackedLiftThroughWithGeometry P near a) : WindowTrackedLiftThrough P near a := by
  obtain ⟨jets, side, θ, lead, positive, lift⟩ := held
  exact ⟨jets, side, θ, lead, positive, fun W jet taylor weight angles room ι A marks controls how carries same =>
    WindowTrackedPointsAtWithGeometry.forget P (lift W jet taylor weight angles room ι A marks controls how carries same)⟩

/-- The selected tracked lifts supply the point clause at each fixed
working answer of the datum on the same histories.
Source: `03-separation.tex:91–112,1211–1299`, `04-calculus.tex:46–77,695–817`. -/
theorem certifiedBoundedThrough_windowHistories (P : OwnAnswers V growth) (S : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : P.FirstRoomsIn S) (regime' : PacketRegimeWitness C) (later : (P.windowTrackedHistories S regime within).LaterFamilies)
    (targets : (P.windowTrackedHistories S regime within).TargetFamilies)
    (probes : (P.windowTrackedHistories S regime within).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (lifts : ∀ R, WindowTrackedLiftThrough P near (P.first R)) :
    CertifiedBoundedThrough ((P.windowTrackedHistories S regime within).datum regime' later targets probes order coherence) V.mark := by
  intro L₀ hL₀
  obtain ⟨jets, side, θ, Dfix, θ0, lift⟩ := lifts L₀
  refine ⟨P.answers.working (P.first L₀), (P.answers.working (P.first L₀)).ordinary.smaller, jets, side, θ, Dfix,
    (P.answers.working (P.first L₀)).ordinary.smaller_open, (P.answers.working (P.first L₀)).ordinary.contains_germ, θ0,
    (P.paid L₀).1, (P.joins L₀).trans hL₀,
    fun W jetW taylorW sideW epsW boxes ι A lift' controls inControls carries marks => ?_⟩
  obtain ⟨K, H, points⟩ := lift W jetW taylorW sideW epsW boxes ι A lift' controls inControls carries marks
  refine ⟨K, H, fun Lc sign j i z inRoom height belowSide dist far => ?_⟩
  obtain ⟨ψ, B, E, bounds, controls, mono, held, forward, split, anchorsFar, rate, withinK, strip, anchored, behind, clauses⟩ :=
    points Lc sign j i z inRoom height belowSide dist far
  exact ⟨ψ, OwnAnswers.selectWindowTracked S regime within (P.first L₀) bounds held forward split controls anchorsFar rate, mono,
    ⟨P.first L₀, rfl, held⟩,
    OwnAnswers.selectWindowTracked_growth (P := P) (S := S) (regime := regime) (within := within) (P.first L₀) bounds held forward split
      controls anchorsFar rate (PacketRequest.refines_refl _),
    strip, withinK, anchored, behind, clauses⟩

#print axioms OwnAnswers.selectWindowTracked
#print axioms OwnAnswers.selectWindowTracked_growth
#print axioms certifiedBoundedThrough_windowHistories

end Hilbert16.CleanRoom.JointGrowth
