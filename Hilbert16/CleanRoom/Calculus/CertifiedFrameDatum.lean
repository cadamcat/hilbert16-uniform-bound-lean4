import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
/-! # The datum of the frame is certified through points

The datum of the frame on its tracked histories certifies the tracked families at the working requests of its answers. For a
lower request the answer chosen for it gives the request of the families; a served lift through the points of the members at
that answer, with the estimates of the answer, is a tracked family, and selected as a family of the histories it is
certified, with the label growth of the extensions of the request on the family and its states.
Source: `03-separation.tex:78–112,1211–1299,1335–1392`; `04-calculus.tex:34–90,223–241,663–713,751–817`. -/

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

end Hilbert16.CleanRoom.JointGrowth
