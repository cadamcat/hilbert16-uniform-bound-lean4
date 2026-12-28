import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.Weighted.Pending.GeometricMoments
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:529–565,664–675`.

The cluster bound gives k and the outer derivative u<=c. Use hinner and hjet at u, and1/l!<=1. Since max(4,delta inverse)>=1 enlarge u to c. The positive finite sum of1+abs(polynomialLoss q) for q<=c bounds the remaining jet loss. Match the displayed component prefactor.
Constants: fixed prefactor at nu and delta; event base unchanged. -/
theorem mixedRetained_component_bound {S : MixedSpec} (J : MixedSmallCostControl S) (hjet : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h delta, 0 < delta →
    MixedRetainedSector S B h → MixedRetainedLowMargin T ν B h delta → ∀ q,
    ‖mixedSmallOuterJet T.cost 0 ν B q h‖ ≤ mixedRetainedJetPrefactor S ν delta q *
      (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)))
    (hinner : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
      (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ k : ℕ, k ≤ mixedSmallClusterBound S ν →
      ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ)‖ ≤ mixedSmallInnerPrefactor S ν) : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h delta, 0 < delta →
    MixedRetainedSector S B h → MixedRetainedLowMargin T ν B h delta →
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ l k,
    k < (mixedSlopeGroup T.cost 0 ν B).card - l →
    ‖mixedSmallResidueComponent T.cost 0 ν B l k h‖ ≤ mixedRetainedComponentPrefactor S ν delta *
      (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
  intro ν hν T B h delta hdelta hsector hmargin hgroup l k hk
  let c := mixedSmallClusterBound S ν
  let G := mixedSlopeGroup T.cost 0 ν B
  let u := G.card - 1 - l - k
  let I := mixedSmallInnerPrefactor S ν
  let W := mixedRetainedWeakPrefactor S ν delta
  let R := max 4 delta⁻¹
  let L := mixedPolynomialLoss u
  let X := mixedSmallResidueBase S ^ (T.eventCount + 1) /
    (T.eventCount.factorial : ℝ)
  have hcluster : (mixedCollisionCluster T.cost 0 ν).card ≤ c := by
    simpa [c, mixedSmallClusterBound] using
      (mixedCollisionCluster_card_le S.fastLower_positive T (J.main_pair T))
  have hgroup_subset : G ⊆ mixedCollisionCluster T.cost 0 ν := by
    intro j hj
    exact (Finset.mem_filter.mp hj).1
  have hgroup_card : G.card ≤ c := (Finset.card_le_card hgroup_subset).trans hcluster
  have hk' : k < G.card := lt_of_lt_of_le hk (Nat.sub_le _ _)
  have hkbound : k ≤ c := hk'.le.trans hgroup_card
  have huG : u ≤ G.card := by
    dsimp [u]
    exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have hubound : u ≤ c := huG.trans hgroup_card
  have hA : ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 /
      (k.factorial : ℂ)‖ ≤ I := by
    exact hinner ν hν T B hgroup k hkbound
  have hO : ‖mixedSmallOuterJet T.cost 0 ν B u h‖ ≤
      mixedRetainedJetPrefactor S ν delta u * X := by
    exact hjet ν hν T B h delta hdelta hsector hmargin u
  have hI_nonneg : 0 ≤ I := (norm_nonneg _).trans hA
  have hW_nonneg : 0 ≤ W := by
    dsimp [W, mixedRetainedWeakPrefactor, pairProductPrefactor]
    positivity
  have hR_one : 1 ≤ R := by
    dsimp [R]
    exact le_trans (by norm_num) (le_max_left _ _)
  have hR_nonneg : 0 ≤ R := le_trans (by norm_num) hR_one
  have hL_nonneg : 0 ≤ L := by
    dsimp [L, mixedPolynomialLoss, mixedPolynomialMomentScale]
    have hK : 0 <
        (geometric_moment_factorial_bound (1 / 2 : ℝ) (by norm_num) (by norm_num)).choose :=
      (geometric_moment_factorial_bound (1 / 2 : ℝ) (by norm_num) (by norm_num)).choose_spec.1
    positivity
  have hX_nonneg : 0 ≤ X := by
    dsimp [X, mixedSmallResidueBase, mixedSmallProductBase, pairProductBase]
    positivity
  have hjetfactor : mixedRetainedJetPrefactor S ν delta u = W * (R ^ u * L) := by
    dsimp [mixedRetainedJetPrefactor, W, R, L]
    ring
  have hLbound : L ≤ 1 + |L| := by
    dsimp [L]
    linarith [le_abs_self (mixedPolynomialLoss u)]
  have hsum : 1 + |L| ≤
      ∑ q ∈ Finset.range (c + 1), (1 + |mixedPolynomialLoss q|) := by
    dsimp [L]
    exact Finset.single_le_sum
      (f := fun q : ℕ => 1 + |mixedPolynomialLoss q|)
      (fun q hq => by positivity)
      (Finset.mem_range.mpr (by omega))
  have hpow : R ^ u ≤ R ^ c := by
    exact pow_le_pow_right₀ hR_one hubound
  have hjetpower : R ^ u * L ≤ R ^ c *
      (∑ q ∈ Finset.range (c + 1), (1 + |mixedPolynomialLoss q|)) := by
    calc
      R ^ u * L ≤ R ^ u * (1 + |L|) :=
        mul_le_mul_of_nonneg_left hLbound (pow_nonneg hR_nonneg _)
      _ ≤ R ^ c * (1 + |L|) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ R ^ c * (∑ q ∈ Finset.range (c + 1), (1 + |mixedPolynomialLoss q|)) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg hR_nonneg _)
  have hImax : I ≤ max 1 I := le_max_right _ _
  have hWmax : W ≤ max 1 W := le_max_right _ _
  have hImax_nonneg : 0 ≤ max 1 I := le_trans (by norm_num) (le_max_left _ _)
  have hWmax_nonneg : 0 ≤ max 1 W := le_trans (by norm_num) (le_max_left _ _)
  have hjetfactor_nonneg : 0 ≤ W * (R ^ u * L) :=
    mul_nonneg hW_nonneg (mul_nonneg (pow_nonneg hR_nonneg _) hL_nonneg)
  have hcoeff : I * (W * (R ^ u * L)) ≤ mixedRetainedComponentPrefactor S ν delta := by
    unfold mixedRetainedComponentPrefactor
    calc
      I * (W * (R ^ u * L)) ≤ I * (max 1 W * (R ^ u * L)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hWmax (mul_nonneg (pow_nonneg hR_nonneg _) hL_nonneg)) hI_nonneg
      _ ≤ max 1 I * (max 1 W * (R ^ u * L)) :=
        mul_le_mul_of_nonneg_right hImax
          (mul_nonneg hWmax_nonneg
            (mul_nonneg (pow_nonneg hR_nonneg _) hL_nonneg))
      _ ≤ max 1 I * (max 1 W *
          (R ^ c * ∑ q ∈ Finset.range (c + 1), (1 + |mixedPolynomialLoss q|))) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_left hjetpower hWmax_nonneg
        · exact hImax_nonneg
      _ = max 1 I * max 1 W * R ^ c *
          ∑ q ∈ Finset.range (c + 1), (1 + |mixedPolynomialLoss q|) := by ring
  have hO_nonneg : 0 ≤ mixedRetainedJetPrefactor S ν delta u * X :=
    le_trans (norm_nonneg _) hO
  have hmul :
      ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ)‖ *
        ‖mixedSmallOuterJet T.cost 0 ν B u h‖ ≤
      I * (mixedRetainedJetPrefactor S ν delta u * X) :=
    mul_le_mul hA hO (norm_nonneg _) hI_nonneg
  have hfac : 1 ≤ (l.factorial : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero l))
  have hfacpos : 0 < (l.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos l
  have hcomponent :
      ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ) *
        mixedSmallOuterJet T.cost 0 ν B u h / (l.factorial : ℂ)‖ ≤
      I * (mixedRetainedJetPrefactor S ν delta u * X) := by
    rw [norm_div, norm_mul, Complex.norm_natCast]
    calc
      _ ≤ (I * (mixedRetainedJetPrefactor S ν delta u * X)) /
          (l.factorial : ℝ) :=
          div_le_div_of_nonneg_right hmul (by positivity)
      _ ≤ I * (mixedRetainedJetPrefactor S ν delta u * X) :=
          div_le_self (mul_nonneg hI_nonneg hO_nonneg) hfac
  calc
    ‖mixedSmallResidueComponent T.cost 0 ν B l k h‖ =
        ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ) *
          mixedSmallOuterJet T.cost 0 ν B u h / (l.factorial : ℂ)‖ := by
      rfl
    _ ≤ I * (mixedRetainedJetPrefactor S ν delta u * X) := hcomponent
    _ = (I * (W * (R ^ u * L))) * X := by rw [hjetfactor]; ring
    _ ≤ mixedRetainedComponentPrefactor S ν delta * X :=
      mul_le_mul_of_nonneg_right hcoeff hX_nonneg

end Hilbert16.MixedLayers
