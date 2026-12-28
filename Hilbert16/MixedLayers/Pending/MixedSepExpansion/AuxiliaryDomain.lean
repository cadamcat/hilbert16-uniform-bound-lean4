import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryResidueNormal
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighNormalDomain
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalFamily
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.SeedCoefficientBound
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # An open punctured domain for all auxiliary residue derivatives -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def auxiliaryDomain {S : MixedSpec} (G : MixedTreeCoefficients S) (r : ℝ) : Set (AuxiliaryPoint S) :=
  {q | q.1 3 ≠ 0 ∧ q.1 5 ≠ 0 ∧ ‖q.1 4‖ < r * ‖q.1 3‖ ∧
    q.2 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)}

theorem auxiliaryDomain_isOpen {S : MixedSpec} (G : MixedTreeCoefficients S) (r : ℝ) :
    IsOpen (auxiliaryDomain G r) := by
  have h1 : IsOpen {q : AuxiliaryPoint S | q.1 3 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have h2 : IsOpen {q : AuxiliaryPoint S | q.1 5 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have h3 : IsOpen {q : AuxiliaryPoint S | ‖q.1 4‖ < r * ‖q.1 3‖} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h4 : IsOpen {q : AuxiliaryPoint S | q.2 ∈
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)} :=
    (coefficientBox_isOpen _ _ _ _).preimage continuous_snd
  exact h1.inter (h2.inter (h3.inter h4))

theorem exists_auxiliary_residue_normal {S : MixedSpec} (G : MixedTreeCoefficients S)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : mixedTreeChargeSet S c₀) :
    ∃ r : ℝ, 0 < r ∧ NormallySummableOn (auxiliaryResidueTerm c₀ ν) (auxiliaryDomain G r) := by
  have hν : 0 ≤ (ν : ℝ) := by
    obtain ⟨T, hT⟩ := ν.property
    exact mixedMainCharge_nonneg hrates hc₀.le T hT
  obtain ⟨ρ, M, hρ, hM, hb⟩ := exists_separated_sum_coefficient_bound G hc₀ hrates hfast ν hν
  obtain ⟨Bs, c, hs⟩ := separated_sum_uniform_support hc₀ hrates hfast ν
  refine ⟨ρ / 2, by positivity, ?_⟩
  apply auxiliaryResidue_normal_of_bound c₀ ν Bs c ρ (ρ / 2) M hρ
    (by positivity) (by linarith) hM (auxiliaryDomain G (ρ / 2)) (auxiliaryDomain_isOpen G _)
    (fun q hq => hq.1) (fun q hq => hq.2.1)
  · intro q hq
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hq.1)]
    exact hq.2.2.1.le
  · intro B l e q hq
    exact hb B l e q.2 hq.2.2.2
  · exact hs

end Hilbert16.MixedLayers.MixedSepExpansion
