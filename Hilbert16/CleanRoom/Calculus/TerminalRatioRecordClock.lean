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
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberBoundedSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberExplicitRatios
import Hilbert16.CleanRoom.Calculus.NumberLargeSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalWeightedComparisons
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.SourceRatiosPackage
/-! # A bounded-clock gate for the source-ratio geometry

Source: `03-separation.tex:521–795,1335–1427`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The source comparison and its readiness inventory are chosen on the same witness. -/
theorem exists_explicit_source_ratios_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    {v : ℝ} (proxyClock : ClockValuesAtMost B.far.threshold v) (qClock : ClockValuesAtMost Q.far.threshold v)
    (e : ℝ) (he : 0 < e) (heps : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j)
    (N L₀ : ℝ) (hN : 0 ≤ N)
    (hspeed : ∀ i (j : Fin m) (hj : j.val + 1 < m) u, (A.test i).geometry.commonStart < u →
      L₀ ≤ (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      ((A.test i).path.rate j u - (A.test i).path.rate ⟨j.val + 1, hj⟩ u) /
          ((A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        N * (A.test i).path.rate ⟨j.val + 1, hj⟩ u)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child) :
    ∃ X : ExplicitSourceRatios G B, ClockValuesAtMost X.far.threshold v ∧
      X.comparison = sourceRatioComparison B.comparison ∧
      (∀ ρ M, X.boundedFactor ρ M =
        boundedSlopeFactor G.sourcePrecision B.comparison ρ M (∑ j, Q.epsilon j) e) ∧
      (∀ ρ low high, X.centralFactor ρ low high =
        boundedCentralSlopeFactor G.sourcePrecision B.comparison ρ high (∑ j, Q.epsilon j) e) ∧
      (∀ ρ, X.largeFactor ρ = largeSlopeSourceFactor N B.comparison ρ acoef (∑ r, ∑ l, |F.coefficient r l|)) := by
  obtain ⟨far₁, fClock₁, h₁, hfringe⟩ := exists_proxy_fringe_comparisons_absolute_clockWithin Q B proxyClock qClock
  obtain ⟨far₂, fClock₂, _, hcentral⟩ := exists_proxy_central_comparisons_explicit_clockWithin B proxyClock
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
    bounded_slope := fun ρ M hρ hM => exists_bounded_slope_source_ratio_explicit G Q B far e he heps ρ M hρ hM
    centralFactor := fun ρ _ high =>
      boundedCentralSlopeFactor G.sourcePrecision B.comparison ρ high (∑ j, Q.epsilon j) e
    centralFactor_positive := fun ρ low high _ _ _ =>
      boundedCentralSlopeFactor_pos G.sourcePrecision_positive hεs he
    bounded_central_slope := fun ρ low high hρ hlow hlh =>
      exists_bounded_central_slope_source_ratio_explicit G Q B far e he heps ρ low high hρ hlow hlh
    largeFactor := fun ρ => largeSlopeSourceFactor N B.comparison ρ acoef (∑ r, ∑ l, |F.coefficient r l|)
    largeFactor_positive := fun ρ hρ => largeSlopeSourceFactor_pos B.comparison_positive hρ hacoefpos hSall
    large_slope := fun ρ hρ => by
      obtain ⟨M, hM1, _, H, hH, h⟩ :=
        exists_large_slope_source_ratio_explicit G Q B far N L₀ hN hspeed acoef hacoefpos hacoeff ρ hρ
      subst hM1
      exact ⟨H, hH, h⟩
    escape := exists_source_escape G Q S B growth far }, clockValuesAtMost_combine fClock₁ fClock₂, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

#print axioms exists_explicit_source_ratios_clockWithin

end Hilbert16.CleanRoom
