import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedControls
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ReservedWindowCertifiedReading
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Separation.SuccessorFamilies
/-! # Calibrated samples on a scheduled strip

The estimates of one admitted family bound every selected
subsequence, including the later starting points. The cofinal
separation calculation and the bounded comparison therefore
read the same working histories.
Source: `03-separation.tex:91–112,142–172,1335–1354`,
`04-calculus.tex:42–77,735–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {R W : PacketRequest m n k b} {ι : Type}
  {plan : ∀ L, PlannedPacketRequest C L} {supply : PacketAvailability C plan} {rate : ℝ}

def CalibratedWindowSeeds (supply : PacketAvailability C plan) (rate : ℝ)
    (V : ServedChart C) (near : Set (ComplexSpace n)) (growth : PacketRequest m n k b → ℝ)
    (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (R : PacketRequest m n k b) (width side : ℝ)
    (record : SelectedHistoryFamily supply rate R → Prop) : Prop :=
  ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
    ∀ (Lc : ℕ → ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
      (∀ r, ∀ᶠ q in atTop,
        (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max (Lc r) 0) ≤ (z q).re) →
      (∀ G : RateThreshold m, (∀ e ∈ G.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, G.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : SelectedHistoryFamily supply rate R),
        StrictMono ψ ∧ S.Exact ∧ S.family.threshold.ClockFree ∧
        WindowTrackedFamily V near growth S.family S.evaluation ∧
        PreparedWindowSeedControls V near S.family side ∧
        WithinControls S.family K H side ∧
        (∀ q, CertifiedPathWindow (A.test (i (ψ q))) (S.family.test q)) ∧
        (∀ q, (S.family.test q).workingAnchor - R.backstep + Lc q ≤ (z (ψ q)).re) ∧
        (∀ q, CertifiedPointClauses (A.test (i (ψ q))) (marks (i (ψ q)))
          (S.family.test q) (S.evaluation q) sign j (z (ψ q))) ∧ record S

variable {A : ControlledPacketTests F b W ι} {marks : ι → Bool → Fin m → Tag} {width side : ℝ}

theorem CalibratedWindowSeeds.cofinal {record : SelectedHistoryFamily supply rate R → Prop}
    (seeds : CalibratedWindowSeeds supply rate V near growth A marks R width side record) :
    CofinalWindowSeedsWithControls supply rate V near growth A marks R width side record := by
  obtain ⟨K, H, make⟩ := seeds
  refine ⟨K.bufferPower, fun Lc sign j i z room up low past far => ?_⟩
  obtain ⟨ψ, S, mono, exactS, clock, tracked, controls, bounded, _, behind, read, stored⟩ :=
    make Lc sign j i z room up low past far
  exact ⟨ψ, S, mono, exactS, clock, tracked, controls, fun q => (bounded.2.2.2.2 q).2.1, behind, read, stored⟩

theorem CalibratedWindowSeeds.bounded {D : PacketData C}
    (seeds : CalibratedWindowSeeds D.availability D.uniform_forward_anchors.rateConstant V near
      D.uniform_forward_anchors.growthBound A marks R width side (D.uniform_forward_anchors.certified R)) :
    CertifiedBoundedPointsAt D R side width A marks := by
  obtain ⟨K, H, make⟩ := seeds
  refine ⟨K, H, fun Lc sign j i z room up low past far => ?_⟩
  obtain ⟨ψ, S, mono, exactS, _, tracked, controls, bounded, path, behind, read, stored⟩ :=
    make (fun _ => Lc) sign j i z room up low (fun _ => past) far
  obtain ⟨O, box, strip, _⟩ := controls.strip
  refine ⟨ψ, S, mono, stored, ?_, Hilbert16.CleanRoom.WindowTrackedPath.boundedTestStrips strip, bounded,
    path, behind, read⟩
  intro L paid
  refine ⟨tracked.labels L paid.refines, fun q => ?_⟩
  obtain ⟨_, eq⟩ := exactS q
  change PacketLabelGrowth (D.availability.state (S.history q)).family
    (D.availability.state (S.history q)).evaluation L (D.uniform_forward_anchors.growthBound L)
  rw [eq]
  exact (tracked.member q).labels L paid.refines

#print axioms CalibratedWindowSeeds.cofinal
#print axioms CalibratedWindowSeeds.bounded

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
