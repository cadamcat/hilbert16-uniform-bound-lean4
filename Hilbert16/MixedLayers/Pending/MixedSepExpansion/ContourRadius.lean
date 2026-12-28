import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionCostValues
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionResiduePolynomial
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterDomain
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ClusterIdentity
/-! # Admissible contour radii give the same analytic cluster -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

theorem cluster_radius_independent {r : ℕ} (cost : MixedCostList r) (c₀ ν R R' : ℝ)
    (L H : ℂ) (hν : ν ∈ mixedMainCharges cost c₀)
    (hR : (L, H) ∈ mixedClusterDomain cost c₀ ν R)
    (hR' : (L, H) ∈ mixedClusterDomain cost c₀ ν R') :
    mixedClusterContribution cost c₀ ν R (L, H) =
      mixedClusterContribution cost c₀ ν R' (L, H) := by
  classical
  rw [cluster_eq_filtered_residues cost c₀ ν R L H hν hR,
    cluster_eq_filtered_residues cost c₀ ν R' L H hν hR']
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  have heq := (exactCost_inside_iff cost c₀ ν R L H hR j).trans
    (exactCost_inside_iff cost c₀ ν R' L H hR' j).symm
  simp only [heq]

theorem clusterDomain_isOpen {r : ℕ} (cost : MixedCostList r) (c₀ ν R : ℝ) :
    IsOpen (mixedClusterDomain cost c₀ ν R) := by
  by_cases hR : 0 < R
  · have hfst : IsOpen {x : ℂ × ℂ | x.1 ≠ 0} :=
      isOpen_compl_singleton.preimage continuous_fst
    have hj (j : Fin (r + 1)) : IsOpen {x : ℂ × ℂ |
        if mixedMainCost cost c₀ j = ν then ‖((cost j).2 : ℂ) * x.2‖ < R else
          R < ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * x.1 + ((cost j).2 : ℂ) * x.2‖} := by
      split_ifs
      · exact isOpen_Iio.preimage (continuous_const.mul continuous_snd).norm
      · exact isOpen_Ioi.preimage
          ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).norm
    have heq : mixedClusterDomain cost c₀ ν R = {x : ℂ × ℂ | x.1 ≠ 0} ∩
        ⋂ j : Fin (r + 1), {x : ℂ × ℂ |
          if mixedMainCost cost c₀ j = ν then ‖((cost j).2 : ℂ) * x.2‖ < R else
            R < ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * x.1 + ((cost j).2 : ℂ) * x.2‖} := by
      ext x
      simp only [mixedClusterDomain, hR, true_and, Set.mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [heq]
    exact hfst.inter (isOpen_iInter_of_finite hj)
  · have heq : mixedClusterDomain cost c₀ ν R = ∅ := by
      ext x
      simp only [mixedClusterDomain, Set.mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨_, hpos, _⟩
      exact hR hpos
    rw [heq]
    exact isOpen_empty

theorem variable_radius_analytic {r : ℕ} (Q : MixedClusterCalculus) (cost : MixedCostList r)
    (c₀ ν : ℝ) (hν : ν ∈ mixedMainCharges cost c₀) (R : (ℂ × ℂ) → ℝ)
    (U : Set (ℂ × ℂ)) (hU : IsOpen U)
    (hdom : ∀ p ∈ U, p ∈ mixedClusterDomain cost c₀ ν (R p)) :
    AnalyticOnNhd ℂ (fun p => mixedClusterContribution cost c₀ ν (R p) p) U := by
  intro p hp
  have hfixed := hdom p hp
  apply (Q.cluster_analytic r cost c₀ ν (R p) p hfixed).congr
  filter_upwards [hU.mem_nhds hp, (clusterDomain_isOpen cost c₀ ν (R p)).mem_nhds hfixed]
    with y hy hyfixed
  exact cluster_radius_independent cost c₀ ν (R p) (R y) y.1 y.2 hν hyfixed (hdom y hy)

theorem variable_radius_analytic_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℕ} (Q : MixedClusterCalculus) (cost : MixedCostList r)
    (c₀ ν : ℝ) (hν : ν ∈ mixedMainCharges cost c₀) (d : E → ℂ × ℂ) (R : E → ℝ)
    (U : Set E) (hU : IsOpen U) (hd : AnalyticOnNhd ℂ d U)
    (hdom : ∀ p ∈ U, d p ∈ mixedClusterDomain cost c₀ ν (R p)) :
    AnalyticOnNhd ℂ (fun p => mixedClusterContribution cost c₀ ν (R p) (d p)) U := by
  intro p hp
  have hfixed := hdom p hp
  apply ((Q.cluster_analytic r cost c₀ ν (R p) (d p) hfixed).comp (hd p hp)).congr
  have hneigh : ∀ᶠ y in 𝓝 p, d y ∈ mixedClusterDomain cost c₀ ν (R p) :=
    (hd p hp).continuousAt ((clusterDomain_isOpen cost c₀ ν (R p)).mem_nhds hfixed)
  filter_upwards [hU.mem_nhds hp, hneigh] with y hy hyfixed
  exact cluster_radius_independent cost c₀ ν (R p) (R y) (d y).1 (d y).2 hν
    hyfixed (hdom y hy)

end Hilbert16.MixedLayers.MixedSepExpansion
