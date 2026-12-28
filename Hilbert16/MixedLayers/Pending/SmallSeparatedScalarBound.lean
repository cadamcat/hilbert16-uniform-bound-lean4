import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:529–565,742–753`.

Rewrite by R.laurent_eq and unfold the finite component coefficient sum. Its cluster has at most c=floor(2ν/fastLower)+1 gaps by J.main_pair. In a nonzero selected summand, k<c and q=(e+n+k).toNat<=e.toNat+2c. Z.coefficient_bound applies; since rho>0, rho<=1 and mass>=0, the base((1+mass)/rho)>=1 so enlarge q to that fixed order. Sum at most c terms. Empty groups give zero. Constants: fixed Q=e.toNat+2c; the bound is uniform in B,l and all trees; no new coefficient array. -/
theorem mixedSmall_separated_scalar_bound {S : MixedSpec} (R : MixedSmallResidueCalculus)
    (J : MixedSmallCostControl S) (P : MixedSmallDiskControl S) (Z : MixedSmallCoefficientBounds S)
    (hrho : mixedSmallRatioRadius S ≤ 1) :
    ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l e,
    ‖mixedSeparatedCoefficient T.cost 0 ν B l e‖ ≤
      (mixedSmallClusterBound S ν : ℝ) * mixedSmallComponentPrefactor S ν *
        (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) *
          ((1 + (T.mass : ℝ)) / mixedSmallRatioRadius S) ^ mixedSmallLaurentOrder S ν e := by
  intro ν hν T B l e
  rw [← R.laurent_eq]
  set C := mixedCollisionCluster T.cost 0 ν with hC
  set G := mixedSlopeGroup T.cost 0 ν B with hG
  set c := mixedSmallClusterBound S ν
  set n := (C \ G).card with hn
  have hGC : G ⊆ C := by
    dsimp [G, C, mixedSlopeGroup]
    exact Finset.filter_subset _ _
  have hdecomp : n + G.card = C.card := by
    dsimp [n]
    exact Finset.card_sdiff_add_card_eq_card hGC
  have hcluster : C.card ≤ c := by
    dsimp [C, c]
    simpa [mixedSmallClusterBound] using
      (mixedCollisionCluster_card_le S.fastLower_positive T (J.main_pair T))
  have hterms : G.card - l ≤ c := by
    calc
      G.card - l ≤ G.card := Nat.sub_le _ _
      _ ≤ C.card := Finset.card_le_card hGC
      _ ≤ c := hcluster
  have hmass : 0 ≤ (T.mass : ℝ) := Nat.cast_nonneg _
  have hnum : 1 ≤ 1 + (T.mass : ℝ) := by linarith
  have hbase : 1 ≤ (1 + (T.mass : ℝ)) / mixedSmallRatioRadius S := by
    rw [le_div_iff₀ P.radius_positive]
    simpa using le_trans hrho hnum
  let A : ℝ := mixedSmallComponentPrefactor S ν *
    (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))
  let X : ℝ := ((1 + (T.mass : ℝ)) / mixedSmallRatioRadius S) ^
    mixedSmallLaurentOrder S ν e
  let K : ℝ := A * X
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (Z.prefactor_positive ν).le
      (div_nonneg (pow_nonneg (le_trans zero_le_one Z.base_one) _)
        (by positivity))
  have hX : 0 ≤ X := by
    dsimp [X]
    exact pow_nonneg (by positivity) _
  have hK : 0 ≤ K := by dsimp [K]; exact mul_nonneg hA hX
  by_cases hGne : G.Nonempty
  · have hGne' : (mixedSlopeGroup T.cost 0 ν B).Nonempty := by
      rwa [← hG]
    unfold mixedSmallLaurentCoefficient
    rw [← hC, ← hG]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (G.card - l),
        ‖if 0 ≤ e + ((C \ G).card : ℤ) + k then
          iteratedDeriv (e + ((C \ G).card : ℤ) + k).toNat
            (mixedSmallResidueComponent T.cost 0 ν B l k) 0 /
              (((e + ((C \ G).card : ℤ) + k).toNat.factorial : ℂ))
        else 0‖ ≤ K := by
      intro k hk
      have hkl : k < G.card - l := Finset.mem_range.mp hk
      have hkG : k ≤ G.card := (Nat.le_of_lt hkl).trans (Nat.sub_le _ _)
      have hnk : n + k ≤ c := by
        calc
          n + k ≤ n + G.card := Nat.add_le_add_left hkG n
          _ = C.card := hdecomp
          _ ≤ c := hcluster
      by_cases hsel : 0 ≤ e + ((C \ G).card : ℤ) + k
      · simp only [if_pos hsel]
        let q : ℕ := (e + (n : ℤ) + k).toNat
        have hq : q ≤ mixedSmallLaurentOrder S ν e := by
          dsimp [q, mixedSmallLaurentOrder, c] at *
          have hnk' : (n : ℤ) + k ≤ mixedSmallClusterBound S ν := by
            exact_mod_cast hnk
          omega
        have hqdef : q = (e + ((C \ G).card : ℤ) + k).toNat := by
          simp [q, hn]
        rw [← hqdef]
        have hcoeff := Z.coefficient_bound ν hν T B l k hGne' hkl q
        have hpower :
            ((1 + (T.mass : ℝ)) / mixedSmallRatioRadius S) ^ q ≤
              ((1 + (T.mass : ℝ)) / mixedSmallRatioRadius S) ^
                mixedSmallLaurentOrder S ν e :=
          pow_le_pow_right₀ hbase hq
        dsimp [K, A, X]
        exact hcoeff.trans (mul_le_mul_of_nonneg_left hpower hA)
      · simp only [if_neg hsel, norm_zero]
        exact hK
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hterms' : ((G.card - l : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hterms
    calc
      ((G.card - l : ℕ) : ℝ) * K ≤ (c : ℝ) * K :=
        mul_le_mul_of_nonneg_right hterms' hK
      _ = (c : ℝ) * mixedSmallComponentPrefactor S ν *
            (mixedSmallResidueBase S ^ (T.eventCount + 1) /
              (T.eventCount.factorial : ℝ)) *
            ((1 + (T.mass : ℝ)) / mixedSmallRatioRadius S) ^
              mixedSmallLaurentOrder S ν e := by
        dsimp [K, A, X, c]
        ring
  · have hGempty : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hGne
    have hlength : (mixedSlopeGroup T.cost 0 ν B).card - l = 0 := by
      simpa [G] using (show G.card - l = 0 by simp [hGempty])
    simp only [mixedSmallLaurentCoefficient, hlength, Finset.range_zero,
      Finset.sum_empty, norm_zero]
    calc
      0 ≤ (c : ℝ) * K := mul_nonneg (Nat.cast_nonneg c) hK
      _ = (c : ℝ) * mixedSmallComponentPrefactor S ν *
            (mixedSmallResidueBase S ^ (T.eventCount + 1) /
              (T.eventCount.factorial : ℝ)) *
            ((1 + (T.mass : ℝ)) / mixedSmallRatioRadius S) ^
              mixedSmallLaurentOrder S ν e := by
        dsimp [K, A, X]
        ring

end Hilbert16.MixedLayers
