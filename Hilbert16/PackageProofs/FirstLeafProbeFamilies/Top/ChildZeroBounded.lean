import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.Sources.CoupledGrowthPropagation
import Hilbert16.Blueprint.FlagCalculus.Sources.SeparationSourceEnvelope
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.BoundedCutHeights
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.BoundedWeightedCuts
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.Pending.ProxyStarts
import Hilbert16.Retest.PrefixSupport
/-!
# Common bounded cuts for the actual earlier-child family

The separately retained proxy construction chooses its domain once.
Growth, source ratios, preliminary orders and bounded weighted cuts are
all formed on that same domain and original coupled family.
Source: 03-separation.tex:799–899,1211–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- The original first-leaf data discharge the whole zero subtree, then
retain one bounded-start proxy choice through the weighted estimate. -/
theorem probe_zero_child_bounded (D : PacketData C)
    (ν : Hilbert16.Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (p : Fin m) (hp : p.val + 1 < m) (a : ℝ) (earlier : a < exponentCoordinates m ν p)
    (G : CoupledFamily S.family S.evaluation ⟨p.val + 1, hp⟩
      (Function.update (exponentCoordinates m ν) p a))
    (selection : SelectedCoupledFamily D.pathSupply G) (Q : CoupledQuantitativeControl G) :
    ∃ source : CoupledSourceEnvelope G, ∃ B : CoupledProxyFamily G,
      ∃ raw : CoupledGrowth G, ∃ growth : CoupledProxyGrowth G B,
      ∃ ratios : CoupledSourceRatios G B,
        CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update (exponentCoordinates m ν) p a) ∧
        PreliminaryCoupledDecay G B ∧
        ∃ (M : ℝ) (left : ℕ → ℝ) (C₀ L : ℝ), 0 ≤ M ∧ 0 ≤ C₀ ∧ 0 ≤ L ∧
          (∀ i, (S.family.test i).workingAnchor - R.backstep ≤ left i ∧
            left i ≤ (S.family.test i).workingAnchor + M ∧
            (S.family.test i).workingAnchor - R.backstep + growth.backstep ≤ left i ∧
            (B.narrowing i).geometry.commonStart < left i ∧
            BddAbove (leftProxyHeights B i (left i)) ∧
            (leftProxyHeights B i (left i)).Nonempty ∧
            0 ≤ sSup (leftProxyHeights B i (left i))) ∧
          (∀ i H, 0 < H → ∀ z ∈ B.domain i, left i < z.re →
            ‖B.value i z‖ ≤ Real.exp (C₀ + growth.constant * (B.scale i ⟨p.val + 1, hp⟩ z).re +
              max (H * sSup (leftProxyHeights B i (left i)))
                (sSup (weightedSourceHeights B i (left i) H G.sourcePrecision)) - H * B.x i z)) ∧
          (∀ i u, (S.family.test i).workingAnchor + L ≤ u → left i < u ∧
            4 * (S.family.test i).path.referenceLog ⟨p.val + 1, hp⟩ (left i) ≤
              (S.family.test i).path.referenceLog ⟨p.val + 1, hp⟩ u) ∧
          ∀ ρ : ℝ, 0 < ρ → ∃ H : RateThreshold m,
            (∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1) ∧
            ∀ i z, z ∈ centralCoupledTargets B i → H.Ready (S.family.test i).path z.re →
              (S.family.test i).workingAnchor + L ≤ z.re →
              sSup (leftProxyHeights B i (left i)) ≤ ρ * B.x i z := by
  have zero : CoupledSubtreeZero C ⟨p.val + 1, hp⟩
      (Function.update (exponentCoordinates m ν) p a) := by
    unfold CoupledSubtreeZero
    rw [← child_label_next_prefix p (exponentCoordinates m ν) a hp]
    exact firstPaired_earlier_child first p a earlier
  have positive : 0 < (⟨p.val + 1, hp⟩ : Fin m).val := Nat.succ_pos _
  obtain ⟨source⟩ := Packages.separation_source_envelope G Q
  obtain ⟨B, Kstart, starts⟩ := probe_selected_proxies_with_bounded_starts S G Q source positive
  obtain ⟨⟨raw⟩, ⟨growth⟩⟩ := coupled_growth_propagation G Q B
  obtain ⟨ratios⟩ := Packages.separation_source_ratios G Q source B growth
  have preliminary :=
    Packages.separation_zero_subtree_preliminary D D.pathSupply G selection Q B zero
  obtain ⟨M, left, C₀, hM, hC₀, hleft, hbound⟩ :=
    probe_bounded_weighted_cuts Q positive B growth ratios preliminary Kstart starts
  obtain ⟨L, hL, hgap⟩ := probe_bounded_cut_reference_gap B growth positive M hM left
    (fun i => (hleft i).2.2.1) (fun i => (hleft i).2.1)
  refine ⟨source, B, raw, growth, ratios, zero, preliminary,
    M, left, C₀, L, hM, hC₀, hL, hleft, hbound, hgap, ?_⟩
  intro ρ hρ
  obtain ⟨H, hexpr, hfrac⟩ := probe_bounded_cut_height_fraction B ratios left
    (fun i => (hleft i).2.2.2.2.2.1) ρ hρ
  exact ⟨H, hexpr, fun i z hz hr ht => hfrac i z hz hr (hgap i z.re ht).2⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
