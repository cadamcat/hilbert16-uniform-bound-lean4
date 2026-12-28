import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.BoundedSlopeSuppression.QuarterWeights
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutClockThresholds
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.LargeSlopeCentral.ExponentialGap
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.PackageProofs.WideRectangleUpgrade.TransitionParameters
/-!
# One parent threshold for an entire bounded successor upgrade

Common forward readiness, bounded proxy starts and an anchor clock give
one numerical threshold before all members. No individual return times
enter its construction. Source: 03-separation.tex:91–112,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R R₁ : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {A₁ : ControlledPacketTests F b R₁ ι} {E₁ : ∀ i, PacketEvaluation C (A₁.test i)}
  {p q : Fin m} {ell ell₁ : Space m}

/-- A single allowed parent threshold covers every successor proxy start,
anchor margin and upgrade readiness condition, retaining parent readiness. -/
theorem leaf_uniform_successor_far (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (G₁ : CoupledFamily A₁ E₁ q ell₁)
    (Q₁ : CoupledQuantitativeControl G₁) (hq : 0 < q.val)
    (B : CoupledProxyFamily G₁) (U : PrecedingTransitionUpgrade G₁ B)
    (same : ∀ i, SamePacketPath (A.test i) (A₁.test i))
    (clock : ∃ t ∈ A.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset K : ℝ)
    (anchor : ∀ i, (A₁.test i).workingAnchor ≤ (A₁.test i).path.anchor + offset)
    (starts : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A₁.test i).workingAnchor + K) :
    ∃ H : CoupledFarThreshold G,
      (∀ i u, H.threshold.Ready (A.test i).path u →
        Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i u, H.threshold.Ready (A.test i).path u →
        (B.narrowing i).geometry.commonStart < u ∧
        (A₁.test i).workingAnchor + U.anchorMargin ≤ u ∧
        U.far.threshold.Ready (A₁.test i).path u := by
  obtain ⟨T, hT⟩ := Q₁.forward_ready hq U.far.threshold U.far.expressions
  -- one fixed distance after the working anchor: past the far position and the clock positions
  let s := U.far.threshold.largestValue + |T| + |A₁.anchorFloor|
  have hs : 0 ≤ s := add_nonneg (add_nonneg U.far.threshold.largestValue_nonneg (abs_nonneg _))
    (abs_nonneg _)
  let L := max (K + 1) (max U.anchorMargin s)
  let H : CoupledFarThreshold G := {
    threshold := ⟨Q.far.threshold.comparisons ++ [(RateExpression.sinceAnchor, offset + L)]⟩
    expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact Q.far.expressions e he
      · have heq : e = (RateExpression.sinceAnchor, offset + L) := List.mem_singleton.mp he
        subst e
        obtain ⟨t, ht, hclock⟩ := clock
        exact ⟨t, ht, hclock.symm⟩
    packet_ready := fun i u hr => Q.far.packet_ready i u
      (fun e he => hr e (List.mem_append_left _ he)) }
  refine ⟨H, fun i u hr e he => hr e (List.mem_append_left _ he), ?_⟩
  intro i u hr
  have hclock := hr (RateExpression.sinceAnchor, offset + L)
    (List.mem_append_right _ (List.mem_singleton_self _))
  change offset + L ≤ u - (A.test i).path.anchor at hclock
  have hanchor : (A₁.test i).workingAnchor + L ≤ u := by
    have heq := (same i).2.2.2.2.1
    linarith [anchor i]
  have hKL : K + 1 ≤ L := le_max_left _ _
  have hmarginL : U.anchorMargin ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hsL : s ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨by linarith [starts i], by linarith, ?_⟩
  have hcw := (A₁.test i).commonStart_lt_workingAnchor
  have haw := (A₁.test i).working_anchor_after_tuning
  have hfl := A₁.anchor_floor i
  have hT₁ := le_abs_self T
  have hF₁ := le_abs_self A₁.anchorFloor
  have hV0 := U.far.threshold.largestValue_nonneg
  have hTa := abs_nonneg T
  have hFa := abs_nonneg A₁.anchorFloor
  have hsdef : s = U.far.threshold.largestValue + |T| + |A₁.anchorFloor| := rfl
  exact hT i u (by linarith) (by linarith)
    (fun e he _ => by linarith [U.far.threshold.le_largestValue he])

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
