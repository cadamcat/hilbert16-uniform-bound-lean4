import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.Separation.SuccessorFamilies
/-! # The datum of the frame is certified through points

The datum of the frame on its tracked histories certifies the tracked families at the working requests of its answers. For a
lower request the answer chosen for it gives the request of the families; a served lift through the points of the members at
that answer, with the estimates of the answer, is a tracked family, and selected as a family of the histories it is
certified, with the label growth of the extensions of the request on the family and its states.
Source: `03-separation.tex:78–112,1211–1299,1335–1392`; `04-calculus.tex:34–90,223–241,663–713,751–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}

/-- A served lift through points of members at an answer of the frame. Before the requests: an order, a side bound and
positive angle bounds `θ`. Then for every request `W` with orders at least the order, side weight at least the side bound,
angles at most `θ` and its larger box inside the smaller box of the working request of the answer, every carried family
`A` of `W` whose members have as lifts the marks of the chart at their free logarithms, and all controls of the family
(`A.WithinControls`: its angular rooms, its slowness on the forward range, its explicit paths, the floor after the common
starts and the offset of the working anchors are among them), controls and one threshold list are fixed before the points; for
every side and band `j` and every sequence of members `i q` with points `z q` in their rooms of the band, at height at least
zero and at most the side of the band of their members, eventually a fixed distance past the cuts of their members
(one width `Dfix`, fixed before the request, and twice the wanted distance `Lc`) and far out at every rate and gap level: along a
subsequence `ψ` a tracked
family at the working request of the answer, with its estimates, clock-free or anchor-clock thresholds, common controls,
receding anchors and logarithms at most twice the speeds, within the controls, slow on one strip with slopes tending to
zero, anchored at its working anchors, whose anchors lie the distance `Lc` behind the points, with the clauses of a certified test at the
points. The served lift through two points of one vertical line tuned at its working anchors
(`exists_servedLiftTwo_anchored`) is its producer.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–112,1211–1299,1335–1392`; `04-calculus.tex:34–77,695–817`. -/
def TrackedLiftThrough (P : OwnAnswers V growth) (near : Set (ComplexSpace n)) (a : P.answers.Answer) : Prop :=
  ∃ (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (Dfix : ℝ), (∀ j, 0 < θ j) ∧
    ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
      (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ (P.answers.working a).ordinary.smaller →
    ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag) (controls : FamilyControls m),
      A.WithinControls controls → V.carrier.Carries A → (∀ i, lift i = V.mark (A.test i).path.freeLog) →
      ∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m),
      ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
        (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) → (∀ q, 0 ≤ signedHeight sign (z q)) →
        (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
        (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (Dfix + 2 * max Lc 0) ≤ (z q).re) →
        (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
          ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
        ∃ (ψ : ℕ → ℕ) (B : ControlledPacketTests F b (P.answers.working a) ℕ) (E : ∀ q, PacketEvaluation C (B.test q))
          (_ : DifferentiatedPacketBounds B E) (_ : UniformFamilyControls B), StrictMono ψ ∧
          TrackedFamily V near growth B E ∧ B.UniformClockFreeThresholds ∧
          (∀ e ∈ B.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor) ∧
          Tendsto (fun q => (B.test q).workingAnchor) atTop atTop ∧
          (∀ q (l : Fin m) (u : ℝ), (B.test q).geometry.commonStart < u →
            (B.test q).path.referenceLog l u ≤ 2 * (B.test q).path.rate l u) ∧
          WithinControls B K H side ∧
          (∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧ Tendsto slope atTop (nhds 0) ∧ ∀ q (z : ℂ), |z.im| < width →
            z ∈ (B.test q).ordinary.domain ∧ ‖deriv (B.test q).ordinary.value z‖ ≤ slope q) ∧
          (∀ q, (B.test q).path.anchor = (B.test q).workingAnchor) ∧
          (∀ q, (B.test q).workingAnchor + Lc ≤ (z (ψ q)).re) ∧
          ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (B.test q) (E q) sign j (z (ψ q))

/-- The datum of the frame on its tracked histories is certified through points when its chosen answers have served lifts
through the points of members. Source: `03-separation.tex:78–112,1211–1299,1335–1392`; `04-calculus.tex:34–90`. -/
theorem certifiedThrough_trackedDatum (P : OwnAnswers V growth) (S : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : P.FirstRoomsIn S) (regime' : PacketRegimeWitness C) (later : (P.trackedHistories S regime within).LaterFamilies)
    (targets : (P.trackedHistories S regime within).TargetFamilies)
    (probes : (P.trackedHistories S regime within).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (lifts : ∀ R, TrackedLiftThrough P near (P.first R)) :
    CertifiedThrough ((P.trackedHistories S regime within).datum regime' later targets probes order coherence) V.mark := by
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
  exact ⟨ψ, OwnAnswers.selectTracked S regime within (P.first L₀) bounds held forward split controls anchorsFar rate, mono,
    ⟨P.first L₀, rfl, held⟩,
    OwnAnswers.selectTracked_growth (P := P) (S := S) (regime := regime) (within := within) (P.first L₀) bounds held forward split
      controls anchorsFar rate (PacketRequest.refines_refl _),
    fun _ _ => by
      obtain ⟨width, slope, wpos, lim, hs⟩ := strip
      exact ⟨width, slope, wpos, lim, fun q z _ hz => hs q z hz⟩,
    withinK, anchored, behind, clauses⟩

#print axioms certifiedThrough_trackedDatum

end Hilbert16.CleanRoom.JointGrowth
