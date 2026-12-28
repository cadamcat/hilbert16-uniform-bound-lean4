import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AbsoluteCentralComparisons
import Hilbert16.CleanRoom.Calculus.AbsoluteFringeComparisons
import Hilbert16.CleanRoom.Calculus.NumberBoundedSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberLargeSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.SourceRatiosPackage
/-! # Source ratios with their factors as functions of the parameters

A record of the cost-to-barrier source ratios (`ExplicitSourceRatios`) whose factors in the three slope regimes are
functions of the target fraction and the slope bounds, with the large-slope threshold `1`, and which gives the Blueprint
record (`ExplicitSourceRatios.toRatios`). It is produced from the source mechanisms (`exists_explicit_source_ratios`)
with the comparison `sourceRatioComparison B.comparison` and the factors `boundedSlopeFactor`,
`boundedCentralSlopeFactor` and `largeSlopeSourceFactor`: they read the source precision, the proxies' comparison
constant, the sum of the angle bounds, a common lower bound of the angles, the speed number and a lower bound of the
positive coefficients. Source: `03-separation.tex:522–795,1376–1379`. -/

set_option autoImplicit false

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

theorem ExplicitSourceRatios.toRatios_far {G : CoupledFamily A E p ell} {B : CoupledProxyFamily G}
    (X : ExplicitSourceRatios G B) : X.toRatios.far = X.far := rfl

theorem ExplicitSourceRatios.toRatios_comparison {G : CoupledFamily A E p ell} {B : CoupledProxyFamily G}
    (X : ExplicitSourceRatios G B) : X.toRatios.comparison = X.comparison := rfl

/-- Source ratios with the comparison `sourceRatioComparison B.comparison` and the factors of the source mechanisms,
for a common lower bound `e` of the angles, a speed number `N` past a level `L₀` and a lower bound `acoef` of the
positive coefficients. Source: `03-separation.tex:522–795,1376–1379`. -/
theorem exists_explicit_source_ratios (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (e : ℝ) (he : 0 < e) (heps : ∀ i j, e ≤ (A.test i).geometry.epsilon j)
    (N L₀ : ℝ) (hN : 0 ≤ N)
    (hspeed : ∀ i (j : Fin m) (hj : j.val + 1 < m) u, (A.test i).geometry.commonStart < u →
      L₀ ≤ (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      ((A.test i).path.rate j u - (A.test i).path.rate ⟨j.val + 1, hj⟩ u) /
          ((A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        N * (A.test i).path.rate ⟨j.val + 1, hj⟩ u)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child) :
    ∃ X : ExplicitSourceRatios G B,
      X.comparison = sourceRatioComparison B.comparison ∧
      (∀ ρ M, X.boundedFactor ρ M =
        boundedSlopeFactor G.sourcePrecision B.comparison ρ M (∑ j, Q.epsilon j) e) ∧
      (∀ ρ low high, X.centralFactor ρ low high =
        boundedCentralSlopeFactor G.sourcePrecision B.comparison ρ high (∑ j, Q.epsilon j) e) ∧
      (∀ ρ, X.largeFactor ρ = largeSlopeSourceFactor N B.comparison ρ acoef (∑ r, ∑ l, |F.coefficient r l|)) := by
  obtain ⟨far₁, h₁, hfringe⟩ := exists_proxy_fringe_comparisons_absolute Q B
  obtain ⟨far₂, _, hcentral⟩ := exists_proxy_central_comparisons_explicit B
  let far := combineCoupledFarThreshold far₁ far₂
  have hεs : 0 ≤ ∑ j, Q.epsilon j := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
  have hSall : 0 ≤ ∑ r, ∑ l, |F.coefficient r l| :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hcomp : 0 < sourceRatioComparison B.comparison := lt_max_of_lt_left proxyFringeComparison_pos
  refine ⟨{
    far := far
    proxy_ready := fun i u h => h₁ i u (combineCoupledFarThreshold_ready h).1
    comparison := sourceRatioComparison B.comparison
    comparison_positive := hcomp
    fringe_comparison := fun i sign hp a ha hready =>
      hfringe (sourceRatioComparison B.comparison) (le_max_left _ _) i sign hp a ha
        (combineCoupledFarThreshold_ready hready).1
    central_comparison := fun i a ha hready => by
      obtain ⟨hlow, hhigh⟩ := hcentral i a ha (combineCoupledFarThreshold_ready hready).2
      have hs : 0 < (A.test i).path.scale p a.re := Real.exp_pos _
      have hc₂ : 0 < proxyCentralComparison B.comparison := proxyCentralComparison_pos B.comparison_positive
      exact ⟨(div_le_div_of_nonneg_left hs.le hc₂ (le_max_right _ _)).trans hlow,
        hhigh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)⟩
    boundedFactor := fun ρ M => boundedSlopeFactor G.sourcePrecision B.comparison ρ M (∑ j, Q.epsilon j) e
    boundedFactor_positive := fun ρ M _ _ => boundedSlopeFactor_pos G.sourcePrecision_positive hεs he
    bounded_slope := fun ρ M hρ hM => exists_bounded_slope_source_ratio_explicit G Q B far e he (fun i j _ => heps i j) ρ M hρ hM
    centralFactor := fun ρ _ high =>
      boundedCentralSlopeFactor G.sourcePrecision B.comparison ρ high (∑ j, Q.epsilon j) e
    centralFactor_positive := fun ρ low high _ _ _ =>
      boundedCentralSlopeFactor_pos G.sourcePrecision_positive hεs he
    bounded_central_slope := fun ρ low high hρ hlow hlh =>
      exists_bounded_central_slope_source_ratio_explicit G Q B far e he (fun i j _ => heps i j) ρ low high hρ hlow hlh
    largeFactor := fun ρ => largeSlopeSourceFactor N B.comparison ρ acoef (∑ r, ∑ l, |F.coefficient r l|)
    largeFactor_positive := fun ρ hρ => largeSlopeSourceFactor_pos B.comparison_positive hρ hacoefpos hSall
    large_slope := fun ρ hρ => by
      obtain ⟨M, hM1, _, H, hH, h⟩ :=
        exists_large_slope_source_ratio_explicit G Q B far N L₀ hN hspeed acoef hacoefpos hacoeff ρ hρ
      subst hM1
      exact ⟨H, hH, h⟩
    escape := exists_source_escape G Q S B growth far }, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

#print axioms ExplicitSourceRatios.toRatios
#print axioms exists_explicit_source_ratios

end Hilbert16.CleanRoom
