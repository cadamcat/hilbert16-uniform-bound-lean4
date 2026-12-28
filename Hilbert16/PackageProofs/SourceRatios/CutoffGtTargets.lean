import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceRatios.CentralComparisons
import Hilbert16.PackageProofs.SourceRatios.CutoffGtBounded
import Hilbert16.PackageProofs.SourceRatios.FringeComparisons
import Hilbert16.PackageProofs.SourceRatios.PrecedingTargets
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.SourceRatios.Targets
/-!
# Fringe and central target ratios for later leading children

Source: 03-separation.tex:535–543,574–616,640–700.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Bounded-slope ratio at preceding-fringe targets for cutoff sources whose leading child lies beyond the outer index.
Source: 03-separation.tex:535–541, 574–616, 640–700. -/
theorem exists_bounded_slope_ratio_cutoff_gt (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (far : CoupledFarThreshold G) :
    ∀ ρ M : ℝ, 0 < ρ → 0 < M →
      ∃ c : ℝ, 0 < c ∧ ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i sign (hp : 0 < p.val) a,
          a ∈ precedingFringeTargets B i sign hp → H.threshold.Ready (A.test i).path a.re →
          precedingSlope (A.test i).path p hp a.re ≤ M →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            (A.test i).geometry.commonStart + 1 ≤ z.re →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sourceSign).sourceBand q)
            (hr : r ∉ Set.range F.freeNode)
            (hbefore : ∀ l, l < (G.packet i sourceSign).sourceBand q → F.coefficient r l = 0)
            (cosineNode : Option (Fin m))
            (hlater : ∀ l, cosineNode = some l → (G.packet i sourceSign).sourceBand q ≤ l),
            ((G.packet i sourceSign).source q).mechanism =
              .cutoff rule r hrj hr hbefore cosineNode hlater →
            ∀ child : Fin m, 0 < F.coefficient r child →
              (∀ l, l < child → F.coefficient r l = 0) → p < child →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ M hρ hM
  obtain ⟨farc, _, compc, hcompc, hfringe⟩ := exists_proxy_fringe_comparisons Q B
  obtain ⟨c, hc, H, hH, hcore⟩ := exists_bounded_cutoff_gt_ratio_core G Q B
    (combineCoupledFarThreshold far farc) ρ M compc hρ hM hcompc
  refine ⟨c, hc, H, fun i u h => (combineCoupledFarThreshold_ready (hH i u h)).1, ?_⟩
  intro i sign hp a ha hready hslope sourceSign q z hz hmz hnz hx rule r hrj hr hbefore cosineNode
    hlater hmech child hpositive hchildbefore hchildp
  exact hcore i hp a ⟨sign, ha.1⟩ hready hslope
    (hfringe compc le_rfl i sign hp a ha (combineCoupledFarThreshold_ready (hH i a.re hready)).2).1
    sourceSign q z hz hmz hnz hx rule r hrj hr hbefore cosineNode hlater hmech child hpositive
    hchildbefore hchildp

/-- Bounded-slope ratio at central targets with slope bounded above and below,
for cutoff sources whose leading child lies beyond the outer index. Source: 03-separation.tex:542–543, 574–616, 640–700. -/
theorem exists_bounded_central_slope_ratio_cutoff_gt (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (far : CoupledFarThreshold G) :
    ∀ ρ low high : ℝ, 0 < ρ → 0 < low → low ≤ high →
      ∃ c : ℝ, 0 < c ∧ ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
          H.threshold.Ready (A.test i).path a.re →
          low ≤ precedingSlope (A.test i).path p hp a.re →
          precedingSlope (A.test i).path p hp a.re ≤ high →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            (A.test i).geometry.commonStart + 1 ≤ z.re →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sourceSign).sourceBand q)
            (hr : r ∉ Set.range F.freeNode)
            (hbefore : ∀ l, l < (G.packet i sourceSign).sourceBand q → F.coefficient r l = 0)
            (cosineNode : Option (Fin m))
            (hlater : ∀ l, cosineNode = some l → (G.packet i sourceSign).sourceBand q ≤ l),
            ((G.packet i sourceSign).source q).mechanism =
              .cutoff rule r hrj hr hbefore cosineNode hlater →
            ∀ child : Fin m, 0 < F.coefficient r child →
              (∀ l, l < child → F.coefficient r l = 0) → p < child →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ low high hρ hlow hlh
  have hhigh : 0 < high := hlow.trans_le hlh
  obtain ⟨farc, _, compc, hcompc, hcentral⟩ := exists_proxy_central_comparisons B
  obtain ⟨c, hc, H, hH, hcore⟩ := exists_bounded_cutoff_gt_ratio_core G Q B
    (combineCoupledFarThreshold far farc) ρ high compc hρ hhigh hcompc
  refine ⟨c, hc, H, fun i u h => (combineCoupledFarThreshold_ready (hH i u h)).1, ?_⟩
  intro i hp a ha hready hlowa hslope sourceSign q z hz hmz hnz hx rule r hrj hr hbefore cosineNode
    hlater hmech child hpositive hchildbefore hchildp
  have hxa0 := (hcentral i a ha (combineCoupledFarThreshold_ready (hH i a.re hready)).2).1
  have hr0 : 0 < precedingSlope (A.test i).path p hp a.re := hlow.trans_le hlowa
  have hxa : (A.test i).path.scale p a.re * precedingSlope (A.test i).path p hp a.re /
      (1 + precedingSlope (A.test i).path p hp a.re) / compc ≤ B.x i a := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hcompc.le) hxa0
    rw [div_le_iff₀ (by linarith)]
    have := Real.exp_pos ((A.test i).path.referenceLog p a.re)
    change Real.exp _ * _ ≤ Real.exp _ * (1 + _)
    nlinarith
  exact hcore i hp a ha.1 hready hslope hxa sourceSign q z hz hmz hnz hx rule r hrj hr hbefore
    cosineNode hlater hmech child hpositive hchildbefore hchildp

end Hilbert16.PackageProofs.SourceRatios
