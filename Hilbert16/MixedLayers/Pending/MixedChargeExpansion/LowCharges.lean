import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Nonpositive
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Reconstruction
import Hilbert16.MixedLayers.Pending.SeparatedEstimatePieces
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedEstimate
/-! # Finite low-charge reconstruction -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem low_charge_finite {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (N : ℝ) :
    {ν : ℝ | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N}.Finite := by
  have hfin := ((mixedCost_finite hc₀ hrates N).image
    (fun p : ℚ × ℚ => (p.1 : ℝ) + c₀ * (p.2 : ℝ))).union
      (Set.toFinite ({0, c₀} : Set ℝ))
  refine hfin.subset ?_
  rintro ν ⟨hν, hνN⟩
  rcases hν with ⟨T, hT⟩ | h0 | hc
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hT
    exact Or.inl ⟨T.cost j, ⟨T, j, rfl, hνN.le⟩, rfl⟩
  · exact Or.inr (by simp [h0])
  · exact Or.inr (by simp [hc])

/-- A small cone in the detuning lies inside every inverse-clock disk of radius `τ/Hb`. -/
theorem inverse_clock_radius {τ : ℝ} (hτ : 0 < τ) :
    ∃ L₀ δ : ℝ, 0 < δ ∧ ∀ L H : ℂ, L₀ ≤ L.re → ‖H‖ ≤ δ * L.re →
      ‖L⁻¹‖ < τ / (‖H‖ + 1) := by
  refine ⟨max 1 (4 / τ), τ / 2, by positivity, fun L H hL hH => ?_⟩
  have hre : 0 < L.re := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hL)
  have hn : 0 < ‖L‖ := hre.trans_le (Complex.re_le_norm L)
  have h4 : 4 ≤ τ * L.re := by
    have h := (le_max_right 1 (4 / τ)).trans hL
    rw [div_le_iff₀ hτ] at h
    linarith
  have hsmall : ‖H‖ + 1 < τ * ‖L‖ := by
    have hnorm := mul_le_mul_of_nonneg_left (Complex.re_le_norm L) hτ.le
    nlinarith
  rw [norm_inv, inv_eq_one_div, div_lt_div_iff₀ hn (by positivity)]
  simpa only [one_mul] using hsmall

theorem exists_low_charge_reconstruction {S : MixedSpec} (G : MixedTreeCoefficients S)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (N : ℝ) :
    ∃ L₀ δ : ℝ, 0 < δ ∧ ∀ x ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude)
      (4 * (mixedTreeSize G).inputRadius) (4 * (mixedTreeSize G).parameterRadius),
      ∀ L W : ℂ, L₀ ≤ L.re → ‖W - (c₀ : ℂ) * L‖ ≤ δ * L.re →
        ∀ ν ∈ {ν : ℝ | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
          Summable (chargeClusterTerm c₀ ν ((L, W), x)) ∧
          mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν ((L, W), x) =
            (if (if S.damped then c₀ else 0) = ν then mixedFreeOutput S W x else 0) +
              ∑' T : OrderedMixedTree S, chargeClusterTerm c₀ ν ((L, W), x) T := by
  classical
  let V := {ν : ℝ | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N}
  haveI : Fintype V := (low_charge_finite hc₀ hrates N).fintype
  have hex : ∀ ν : V, ∃ τ : ℝ, 0 < τ ∧ ∀ Hb : ℝ, 1 ≤ Hb →
      ∀ x ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude)
        (4 * (mixedTreeSize G).inputRadius) (4 * (mixedTreeSize G).parameterRadius),
      ∀ L W : ℂ, ‖W - (c₀ : ℂ) * L‖ < Hb → ‖L⁻¹‖ < τ / Hb →
        Summable (chargeClusterTerm c₀ ν ((L, W), x)) ∧
        mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν ((L, W), x) =
          (if (if S.damped then c₀ else 0) = (ν : ℝ) then mixedFreeOutput S W x else 0) +
            ∑' T : OrderedMixedTree S, chargeClusterTerm c₀ ν ((L, W), x) T :=
    fun ν => exists_charge_reconstruction G hc₀ hrates hfast ν
      (mainCharge_nonneg hc₀.le hrates ν.property.1)
  choose τ hτ hrec using hex
  obtain ⟨t, ht, htle⟩ := exists_pos_le_of_finite (Set.finite_range τ)
    (by rintro _ ⟨ν, rfl⟩; exact hτ ν)
  obtain ⟨L₀, δ, hδ, hsmall⟩ := inverse_clock_radius ht
  refine ⟨L₀, δ, hδ, fun x hx L W hL hH ν hν => ?_⟩
  let v : V := ⟨ν, hν⟩
  have hHb : 1 ≤ ‖W - (c₀ : ℂ) * L‖ + 1 := by linarith [norm_nonneg (W - (c₀ : ℂ) * L)]
  apply hrec v _ hHb x hx L W (by linarith)
  exact (hsmall L _ hL hH).trans_le
    (div_le_div_of_nonneg_right (htle _ ⟨v, rfl⟩) (by positivity))

/-- The sum of a tree's cluster integrals below a charge cutoff, before its weight. -/
def lowClusterValue {S : MixedSpec} (c₀ N : ℝ) (p : ℂ × ℂ) (T : OrderedMixedTree S) : ℂ := by
  classical
  exact ∑ ν ∈ (mixedMainCharges T.cost c₀).filter (· < N),
    mixedClusterContribution T.cost c₀ ν
      (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν,
        ‖((T.cost j).2 : ℂ)‖ * ‖p.2 - (c₀ : ℂ) * p.1‖) (p.1, p.2 - (c₀ : ℂ) * p.1)

theorem lowClusterValue_eq_sum {S : MixedSpec} (c₀ N : ℝ) (s : Finset ℝ)
    (hs : ∀ ν, ν ∈ s ↔ ν ∈ mixedMainChargeSet S c₀ ∧ ν < N)
    (x : (ℂ × ℂ) × MixedCoefficientPoint S) (T : OrderedMixedTree S) :
    (∑ ν ∈ s, chargeClusterTerm c₀ ν x T) = T.weight x.2 * lowClusterValue c₀ N x.1 T := by
  classical
  let t := (mixedMainCharges T.cost c₀).filter (· < N)
  have hsub : t ⊆ s := by
    intro ν hν
    obtain ⟨hm, hN⟩ := Finset.mem_filter.mp hν
    exact (hs ν).mpr ⟨Or.inl ⟨T, hm⟩, hN⟩
  calc
    (∑ ν ∈ s, chargeClusterTerm c₀ ν x T) = ∑ ν ∈ t, chargeClusterTerm c₀ ν x T := by
      symm
      apply Finset.sum_subset hsub
      intro ν hν hnot
      have hn : ν ∉ mixedMainCharges T.cost c₀ := by
        intro hm
        exact hnot (Finset.mem_filter.mpr ⟨hm, ((hs ν).mp hν).2⟩)
      simp [chargeClusterTerm, hn]
    _ = T.weight x.2 * lowClusterValue c₀ N x.1 T := by
      rw [lowClusterValue, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν hν
      simp [chargeClusterTerm, (Finset.mem_filter.mp hν).1]

theorem low_charge_sum_eq {S : MixedSpec} (c₀ N : ℝ) (s : Finset ℝ)
    (hs : ∀ ν, ν ∈ s ↔ ν ∈ mixedMainChargeSet S c₀ ∧ ν < N)
    (x : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hrec : ∀ ν ∈ s, Summable (chargeClusterTerm c₀ ν x) ∧
      mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν x =
        (if (if S.damped then c₀ else 0) = ν then mixedFreeOutput S x.1.2 x.2 else 0) +
          ∑' T : OrderedMixedTree S, chargeClusterTerm c₀ ν x T) :
    (∑ ν ∈ s, mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν x) =
      (if (if S.damped then c₀ else 0) < N then mixedFreeOutput S x.1.2 x.2 else 0) +
        ∑' T : OrderedMixedTree S, T.weight x.2 * lowClusterValue c₀ N x.1 T := by
  classical
  have hfree : (if S.damped then c₀ else 0 : ℝ) ∈ mixedMainChargeSet S c₀ := by
    split_ifs <;> simp [mixedMainChargeSet]
  have he : (∑ ν ∈ s,
      if (if S.damped then c₀ else 0) = ν then mixedFreeOutput S x.1.2 x.2 else 0) =
      if (if S.damped then c₀ else 0) < N then mixedFreeOutput S x.1.2 x.2 else 0 := by
    rw [Finset.sum_ite_eq]
    simp only [hs, hfree, true_and]
  simp_rw [Finset.sum_congr rfl (fun ν hν => (hrec ν hν).2), Finset.sum_add_distrib]
  rw [he, ← Summable.tsum_finsetSum (fun ν hν => (hrec ν hν).1)]
  congr 1
  exact tsum_congr (lowClusterValue_eq_sum c₀ N s hs x)

end Hilbert16.MixedLayers.MixedChargeExpansion
