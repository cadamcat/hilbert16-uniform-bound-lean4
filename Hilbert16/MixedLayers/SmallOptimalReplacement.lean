import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.GeometricGevrey
import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.Pending.GevreyParameters
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallActualNormal
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
/-! # Optimal replacement of the actual small-damping sum -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- The fixed-charge remainder is uniform in every clock degree and bounded ordinary argument.
Source: `08-mixed.tex:755–768,1166–1183`. -/
structure MixedSmallOptimalReplacement {S : MixedSpec} (G : MixedTreeCoefficients S) (lamRoom : ℝ) : Prop where
  /-- Source: `08-mixed.tex:755–768,1166–1183`. -/
  optimal : ∀ ν : ℝ, 0 ≤ ν → ∃ eps a M h0 : ℝ, 0 < eps ∧ 0 < a ∧ 0 < M ∧ 0 < h0 ∧
    ∀ l y, y ∈ mixedSmallDampingRoom G lamRoom → ∀ h ∈ mixedSmallTransverse, ‖h‖ < h0 →
    ‖mixedSmallActualSum S ν l (h, y) -
      mixedSmallFullPolynomial S ν l ⌊eps / ‖h‖⌋₊ (h, y)‖ ≤ M * Real.exp (-a / ‖h‖)

  /-- Degrees may be frozen on bins once their lower and upper budgets hold.
  Source: `08-mixed.tex:755–768,1215–1219`. -/
  frozen : ∀ ν : ℝ, 0 ≤ ν → ∃ upper M h0 : ℝ, 0 < upper ∧ 0 < M ∧ 0 < h0 ∧
    ∀ eps : ℝ, 0 < eps → ∀ l y, y ∈ mixedSmallDampingRoom G lamRoom →
    ∀ h ∈ mixedSmallTransverse, ‖h‖ < h0 → ∀ J : ℕ,
    eps / ‖h‖ ≤ ((J + 1 : ℕ) : ℝ) → (J : ℝ) * ‖h‖ ≤ upper →
    ‖mixedSmallActualSum S ν l (h, y) - mixedSmallFullPolynomial S ν l J (h, y)‖ ≤
      M * Real.exp (-geometricGevreyBudgetRate (mixedSmallRatioRadius S) G.ratio eps / ‖h‖)

/-- Geometric data are fixed before the clock degree and bounded ordinary arguments are selected.
Source: `08-mixed.tex:737–768,1215–1219`. -/
def mixedSmallGevreyData {S : MixedSpec} (G : MixedTreeCoefficients S) (lamRoom : ℝ)
    (P : MixedSmallDiskControl S) (AData : MixedSmallNormalActual G lamRoom) (ν : ℝ) :
    GeometricGevreyData (MixedSmallActualIndex S) :=
    { mass := fun i => i.2.mass
      majorant := mixedSmallActualMajorant G ν
      radius := mixedSmallRatioRadius S
      radius_positive := P.radius_positive
      ratio := G.ratio
      ratio_positive := G.ratio_positive
      ratio_small := G.ratio_small
      fiberConstant := max 1 (2 * mixedSmallActualScale S ν)
      fiberConstant_positive := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      nonnegative := AData.majorant_nonnegative ν
      summable := AData.majorant_summable ν
      moments := AData.moments ν
      geometric := fun M => (AData.mass_fiber ν M).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg G.ratio_positive.le M)) }

/-- Apply the geometric low/high mass comparison without changing the original formal coefficients.
Source: `08-mixed.tex:737–768`. -/
theorem mixedSmallOptimalReplacement {S : MixedSpec} (G : MixedTreeCoefficients S) (lamRoom : ℝ)
    (P : MixedSmallDiskControl S) (AData : MixedSmallNormalActual G lamRoom) :
    MixedSmallOptimalReplacement G lamRoom := by
  refine { optimal := ?_, frozen := ?_ }
  · intro ν hν
    let D := mixedSmallGevreyData G lamRoom P AData ν
    have hp := geometricGevrey_parameter_facts D
    refine ⟨geometricGevreyCutoff D.radius D.ratio, geometricGevreyRate D.radius D.ratio,
      geometricGevreyBound D, geometricGevreySmallRadius D.radius,
      hp.cut_positive, hp.rate_positive, hp.bound_positive, hp.small_positive, ?_⟩
    intro l y hy h hh hsmall
    let f : MixedSmallActualIndex S → ℂ → ℂ := fun i h => mixedSmallActualTerm S ν l i (h, y)
    have hf : GeometricGevreyFamily D f :=
      { analytic := fun i => (AData.term_disk ν hν l i y hy).1
        disk_bound := fun i => (AData.term_disk ν hν l i y hy).2
        cone_bound := fun i h hh => AData.term_cone ν hν l i (h, y) ⟨hh, hy⟩ }
    have hc := (geometricGevreyControl D).optimal f hf h hh hsmall
    have hpoly : gevreySumPolynomial f ⌊geometricGevreyCutoff D.radius D.ratio / ‖h‖⌋₊ h =
        mixedSmallFullPolynomial S ν l ⌊geometricGevreyCutoff D.radius D.ratio / ‖h‖⌋₊ (h, y) := by
      unfold gevreySumPolynomial mixedSmallFullPolynomial
      apply Finset.sum_congr rfl
      intro q hq
      change mixedSmallActualCoefficient S ν l q y * h ^ q = _
      rw [AData.coefficient_eq ν hν l q y hy]
    rw [hpoly] at hc
    exact hc
  · intro ν hν
    let D := mixedSmallGevreyData G lamRoom P AData ν
    have hp := geometricGevrey_parameter_facts D
    refine ⟨geometricGevreyCutoff D.radius D.ratio, geometricGevreyBound D,
      geometricGevreySmallRadius D.radius, hp.cut_positive, hp.bound_positive, hp.small_positive, ?_⟩
    intro eps heps l y hy h hh hsmall J hJlow hJhigh
    let f : MixedSmallActualIndex S → ℂ → ℂ := fun i h => mixedSmallActualTerm S ν l i (h, y)
    have hf : GeometricGevreyFamily D f :=
      { analytic := fun i => (AData.term_disk ν hν l i y hy).1
        disk_bound := fun i => (AData.term_disk ν hν l i y hy).2
        cone_bound := fun i h hh => AData.term_cone ν hν l i (h, y) ⟨hh, hy⟩ }
    have hc := (geometricGevreyControl D).comparison eps heps f hf h hh hsmall J hJlow hJhigh
    have hpoly : gevreySumPolynomial f J h = mixedSmallFullPolynomial S ν l J (h, y) := by
      unfold gevreySumPolynomial mixedSmallFullPolynomial
      apply Finset.sum_congr rfl
      intro q hq
      change mixedSmallActualCoefficient S ν l q y * h ^ q = _
      rw [AData.coefficient_eq ν hν l q y hy]
    rw [hpoly] at hc
    exact hc

end Hilbert16.MixedLayers
