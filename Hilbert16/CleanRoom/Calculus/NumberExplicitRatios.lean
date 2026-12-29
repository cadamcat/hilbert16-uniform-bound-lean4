import Hilbert16.CleanRoom.Calculus.NumberBoundedSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberLargeSlopePackage
import Hilbert16.Separation.SourceRatiosPackage
/-! # Source ratios with their factors as functions of the parameters

A record of the cost-to-barrier source ratios (`ExplicitSourceRatios`) whose factors in the three slope regimes are
functions of the target fraction and the slope bounds, with the large-slope threshold `1`, and which gives the Blueprint
record (`ExplicitSourceRatios.toRatios`). It is produced from the source mechanisms (`exists_explicit_source_ratios`)
with the comparison `sourceRatioComparison B.comparison` and the factors `boundedSlopeFactor`,
`boundedCentralSlopeFactor` and `largeSlopeSourceFactor`: they read the source precision, the proxies' comparison
constant, the sum of the angle bounds, a common lower bound of the angles, the speed number and a lower bound of the
positive coefficients. Source: `03-separation.tex:522–795,1376–1379`. -/

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The target comparison of the source ratios for the proxies' comparison constant `c`. -/
noncomputable def sourceRatioComparison (c : ℝ) : ℝ := max proxyFringeComparison (proxyCentralComparison c)

/-- Cost-to-barrier source ratios with the factors given as functions: `boundedFactor ρ M` at preceding-fringe targets
of slope at most `M`, `centralFactor ρ low high` at central targets of slope in `[low, high]`, and the exponent
`largeFactor ρ` at central targets of slope at least `1`. -/
structure ExplicitSourceRatios (G : CoupledFamily A E p ell) (B : CoupledProxyFamily G) where
  far : CoupledFarThreshold G
  proxy_ready : ∀ i u, far.threshold.Ready (A.test i).path u →
    B.far.threshold.Ready (A.test i).path u
  comparison : ℝ
  comparison_positive : 0 < comparison
  fringe_comparison : ∀ i sign (hp : 0 < p.val) a,
    a ∈ precedingFringeTargets B i sign hp → far.threshold.Ready (A.test i).path a.re →
    let r := precedingSlope (A.test i).path p hp a.re
    let expected := (A.test i).path.scale p a.re * r / (1 + r)
    expected / comparison ≤ B.x i a ∧ B.x i a ≤ comparison * expected ∧
      (B.scale i p a).re / comparison ≤ B.x i a ∧ B.x i a ≤ comparison * (B.scale i p a).re
  central_comparison : ∀ i a, a ∈ centralCoupledTargets B i →
    far.threshold.Ready (A.test i).path a.re →
    (A.test i).path.scale p a.re / comparison ≤ B.x i a ∧
      B.x i a ≤ comparison * (A.test i).path.scale p a.re
  boundedFactor : ℝ → ℝ → ℝ
  boundedFactor_positive : ∀ ρ M : ℝ, 0 < ρ → 0 < M → 0 < boundedFactor ρ M
  bounded_slope : ∀ ρ M : ℝ, 0 < ρ → 0 < M →
    ∃ H : CoupledFarThreshold G,
      (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (hp : 0 < p.val) a,
        a ∈ precedingFringeTargets B i sign hp → H.threshold.Ready (A.test i).path a.re →
        precedingSlope (A.test i).path p hp a.re ≤ M →
        ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
          (A.test i).geometry.commonStart + 1 ≤ z.re →
          ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
          boundedFactor ρ M * Real.exp (precedingGap (A.test i).path p hp a.re) /
            precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z
  centralFactor : ℝ → ℝ → ℝ → ℝ
  centralFactor_positive : ∀ ρ low high : ℝ, 0 < ρ → 0 < low → low ≤ high → 0 < centralFactor ρ low high
  bounded_central_slope : ∀ ρ low high : ℝ, 0 < ρ → 0 < low → low ≤ high →
    ∃ H : CoupledFarThreshold G,
      (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        H.threshold.Ready (A.test i).path a.re →
        low ≤ precedingSlope (A.test i).path p hp a.re →
        precedingSlope (A.test i).path p hp a.re ≤ high →
        ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
          (A.test i).geometry.commonStart + 1 ≤ z.re →
          ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
          centralFactor ρ low high * Real.exp (precedingGap (A.test i).path p hp a.re) /
            precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z
  largeFactor : ℝ → ℝ
  largeFactor_positive : ∀ ρ : ℝ, 0 < ρ → 0 < largeFactor ρ
  large_slope : ∀ ρ : ℝ, 0 < ρ →
    ∃ H : CoupledFarThreshold G,
      (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        H.threshold.Ready (A.test i).path a.re →
        1 ≤ precedingSlope (A.test i).path p hp a.re →
        ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
          (A.test i).geometry.commonStart + 1 ≤ z.re →
          ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
          Real.exp (largeFactor ρ * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
            ((G.packet i sourceSign).source q).cost z
  escape : ∀ L : ℝ, 0 < L → ∃ H : CoupledFarThreshold G,
    (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
    ∀ i sign q z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
      (0 < p.val → (A.test i).geometry.commonStart + 1 ≤ z.re) →
      H.threshold.Ready (A.test i).path z.re →
      ((G.packet i sign).source q).value z ≠ 0 →
      L * B.x i z ≤ ((G.packet i sign).source q).cost z ∧
        L * Real.exp z.re ≤ ((G.packet i sign).source q).cost z

/-- The Blueprint record of the source ratios. -/
def ExplicitSourceRatios.toRatios {G : CoupledFamily A E p ell} {B : CoupledProxyFamily G}
    (X : ExplicitSourceRatios G B) : CoupledSourceRatios G B where
  far := X.far
  proxy_ready := X.proxy_ready
  comparison := X.comparison
  comparison_positive := X.comparison_positive
  fringe_comparison := X.fringe_comparison
  central_comparison := X.central_comparison
  bounded_slope ρ M hρ hM := by
    obtain ⟨H, hH, h⟩ := X.bounded_slope ρ M hρ hM
    exact ⟨X.boundedFactor ρ M, X.boundedFactor_positive ρ M hρ hM, H, hH, h⟩
  bounded_central_slope ρ low high hρ hlow hlh := by
    obtain ⟨H, hH, h⟩ := X.bounded_central_slope ρ low high hρ hlow hlh
    exact ⟨X.centralFactor ρ low high, X.centralFactor_positive ρ low high hρ hlow hlh, H, hH, h⟩
  large_slope ρ hρ := by
    obtain ⟨H, hH, h⟩ := X.large_slope ρ hρ
    exact ⟨1, X.largeFactor ρ, one_pos, X.largeFactor_positive ρ hρ, H, hH, h⟩
  escape := X.escape

theorem ExplicitSourceRatios.toRatios_comparison {G : CoupledFamily A E p ell} {B : CoupledProxyFamily G}
    (X : ExplicitSourceRatios G B) : X.toRatios.comparison = X.comparison := rfl

end Hilbert16.CleanRoom
