import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterDomain
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ClusterDomain
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ContourExpansion
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighAnalytic
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighRemainder
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.Nonpositive
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedEstimate
/-! # A common analytic domain for all grouped high tree terms -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem exists_low_cluster_domains {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (N : ℝ) :
    ∃ A δ : ℝ, 0 < δ ∧ ∀ (T : OrderedMixedTree S) (ν : ℝ),
      ν ∈ mixedMainCharges T.cost c₀ → ν < N → ∀ L H : ℂ,
        A ≤ L.re → ‖H‖ ≤ δ * ‖L‖ →
        (L, H) ∈ mixedClusterDomain T.cost c₀ ν
          (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν, ‖((T.cost j).2 : ℂ)‖ * ‖H‖) := by
  classical
  let s := {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N}
  have hs : s.Finite := low_main_charges_finite hc₀ hrates N
  letI := hs.fintype
  choose Aν δν hδν hdom using (fun ν : s => exists_uniform_cluster_domain hc₀ hrates hfast ν
    (mainCharge_nonneg hc₀.le hrates ν.property.1))
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_of_finite (Set.finite_range δν)
    (by rintro _ ⟨ν, rfl⟩; exact hδν ν)
  refine ⟨∑ ν : s, |Aν ν|, δ, hδ, ?_⟩
  intro T ν hν hνN L H hL hH
  let v : s := ⟨ν, Or.inl ⟨T, hν⟩, hνN⟩
  have hA : Aν v ≤ ∑ ν : s, |Aν ν| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun ν : s => |Aν ν|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ v))
  exact hdom v T L H (hA.trans hL)
    (hH.trans (mul_le_mul_of_nonneg_right (hδle _ ⟨v, rfl⟩) (norm_nonneg _)))

theorem exists_highTreeTerm_analytic_domain {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (N : ℝ) :
    ∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ ∀ T : OrderedMixedTree S,
      AnalyticOnNhd ℂ (fun q : (ℂ × ℂ) × MixedCoefficientPoint S => highTreeTerm T c₀ N q.1 q.2)
        ({p : ℂ × ℂ | A < p.1.re ∧ ‖p.2 - (c₀ : ℂ) * p.1‖ < δ * ‖p.1‖} ×ˢ
          mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius)) := by
  obtain ⟨A, δ, hδ, hdom⟩ := exists_low_cluster_domains hc₀ hrates hfast N
  let U : Set (ℂ × ℂ) :=
    {p | max A 1 < p.1.re ∧ ‖p.2 - (c₀ : ℂ) * p.1‖ < δ * ‖p.1‖}
  have hU : IsOpen U := by
    change IsOpen ({p : ℂ × ℂ | max A 1 < p.1.re} ∩
      {p : ℂ × ℂ | ‖p.2 - (c₀ : ℂ) * p.1‖ < δ * ‖p.1‖})
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  refine ⟨max A 1, δ, le_max_right _ _, hδ, ?_⟩
  intro T
  apply highTreeTerm_analytic G Q T c₀ N U hU
  · intro p hp hzero
    have h1 : 1 < p.1.re := (le_max_right A 1).trans_lt hp.1
    rw [hzero, Complex.zero_re] at h1
    linarith
  · intro ν hν p hp
    obtain ⟨hνT, hνN⟩ := Finset.mem_filter.mp hν
    exact hdom T ν hνT hνN p.1 (p.2 - (c₀ : ℂ) * p.1)
      ((le_max_left A 1).trans hp.1.le) hp.2.le

end Hilbert16.MixedLayers.MixedSepExpansion
