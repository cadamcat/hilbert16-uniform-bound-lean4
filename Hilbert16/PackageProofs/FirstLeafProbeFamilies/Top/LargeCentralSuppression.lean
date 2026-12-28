import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.BoundedSlopeSuppression.QuarterWeights
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.LargeSlopeArithmetic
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
# Central suppression from the actual exponential gap weight

The original central comparison bounds the scale-growth term by the proxy
height. Increasing only original numerical log and gap thresholds absorbs
that growth and the additive constant into central double-exponential decay.
Source: 03-separation.tex:944–957,1396–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The original scale bound and central comparison control the growth
term by one common multiple of the same target height. -/
theorem probe_central_proxy_scale_bound (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (i : ι) {a : ℂ}
    (ha : a ∈ centralCoupledTargets B i)
    (hr : ratios.far.threshold.Ready (A.test i).path a.re) :
    (B.scale i p a).re ≤ (B.comparison * ratios.comparison) * B.x i a := by
  have hcentral := (div_le_iff₀ ratios.comparison_positive).mp
    (ratios.central_comparison i a ha hr).1
  calc
    _ ≤ B.comparison * (A.test i).path.scale p a.re :=
      B.scale_real_bound i a (subset_closure ha.1)
    _ ≤ B.comparison * (B.x i a * ratios.comparison) :=
      mul_le_mul_of_nonneg_left hcentral B.comparison_positive.le
    _ = _ := by ring

/-- A common large-slope weighted bound on the actual proxies produces
the original central suppression record, with no multiplicative prefactor. -/
theorem probe_large_central_suppression_of_weight (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (hp : 0 < p.val)
    (C₀ D M c : ℝ) (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) (hM : 0 < M) (hc : 0 < c)
    (T : RateThreshold m)
    (expressions : ∀ e ∈ T.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (bound : ∀ i a, a ∈ centralCoupledTargets B i → T.Ready (A.test i).path a.re →
      M ≤ precedingSlope (A.test i).path p hp a.re →
      ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) *
        (G.sourcePrecision / 2 * Real.exp (c * precedingGap (A.test i).path p hp a.re)) * B.x i a)) :
    Nonempty (LargeSlopeCentralSuppression G B) := by
  obtain ⟨δ, L, U, hδ, hL, hU, hscalar⟩ := probe_large_weight_exponent
    C₀ D (B.comparison * ratios.comparison) ratios.comparison G.sourcePrecision c
    hC₀ hD (mul_pos B.comparison_positive ratios.comparison_positive)
    ratios.comparison_positive G.sourcePrecision_positive hc
  let gap : RateExpression m := .add (.logarithm (previousLevel p hp))
    (.mul (.constant (-1)) (.logarithm p))
  let H : RateThreshold m :=
    ⟨T.comparisons ++ (ratios.far.threshold.comparisons ++ [(.logarithm p, L), (gap, U)])⟩
  have hparts (i : ι) (u : ℝ) (hr : H.Ready (A.test i).path u) :
      T.Ready (A.test i).path u ∧ ratios.far.threshold.Ready (A.test i).path u ∧
      L ≤ (A.test i).path.referenceLog p u ∧ U ≤ precedingGap (A.test i).path p hp u := by
    refine ⟨fun e he => hr e (List.mem_append_left _ he),
      fun e he => hr e (List.mem_append_right _ (List.mem_append_left _ he)), ?_, ?_⟩
    · exact hr (.logarithm p, L)
        (List.mem_append_right _ (List.mem_append_right _ (by simp)))
    · have h := hr (gap, U) (List.mem_append_right _ (List.mem_append_right _ (by simp)))
      simpa only [gap, RateExpression.eval, precedingGap, mul_one, neg_mul, one_mul,
        ← sub_eq_add_neg] using h
  have hHexpr : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact expressions e he
    rcases List.mem_append.mp he with he | he
    · exact ratios.far.expressions e he
    rcases List.mem_cons.mp he with he | he
    · subst e
      obtain ⟨t, ht, heq⟩ := A.logarithm_comparisons p
      exact ⟨t, ht, heq.symm⟩
    · have heq : e = (gap, U) := List.mem_singleton.mp he
      subst e
      obtain ⟨t, ht, heq⟩ := A.gap_comparisons (previousLevel p hp) p
        (by change p.val - 1 < p.val; omega)
      exact ⟨t, ht, heq.symm⟩
  let far : CoupledFarThreshold G := {
    threshold := H
    expressions := hHexpr
    packet_ready := fun i u hr => ratios.far.packet_ready i u (hparts i u hr).2.1
  }
  refine ⟨{
    slopeThreshold := M
    slopeThreshold_positive := hM
    precision := δ
    precision_positive := hδ
    far := far
    bound := ?_
  }⟩
  intro i hp' a ha hanchor hr hslope
  have h := hparts i a.re hr
  apply (bound i a ha h.1 hslope).trans (Real.exp_le_exp.mpr ?_)
  have he := hscalar ((A.test i).path.referenceLog p a.re)
    (precedingGap (A.test i).path p hp a.re) (B.x i a) (B.scale i p a).re
    h.2.2.1 h.2.2.2 (ratios.central_comparison i a ha h.2.1).1
    (probe_central_proxy_scale_bound B ratios i ha h.2.1)
  have hid : (A.test i).path.referenceLog p a.re +
      precedingGap (A.test i).path p hp a.re =
        (A.test i).path.referenceLog (previousLevel p hp) a.re := by
    unfold precedingGap
    ring
  simpa only [hid] using he

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
