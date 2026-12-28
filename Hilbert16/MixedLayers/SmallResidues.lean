import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.MixedLayers.Pending.ReciprocalJetAnalytic
import Hilbert16.MixedLayers.Pending.ReciprocalJetDerivative
import Hilbert16.MixedLayers.Pending.ReciprocalJetNorm
import Hilbert16.MixedLayers.Pending.SmallComponentTaylor
import Hilbert16.MixedLayers.Pending.SmallPoleRoom
import Hilbert16.MixedLayers.Pending.SmallResiduePolynomial
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallResidueDefs
/-! # Assembly of the retained finite residue calculus -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Finite residue formulas, their actual ratio rooms and their canonical Laurent coefficients.
Source: `08-mixed.tex:529–565,707–768`. -/
def mixedSmallResidueCalculus : MixedSmallResidueCalculus where
  room_open := fun cost c₀ ν B => (mixedSmallPoleRoom_spec cost c₀ ν B).1
  zero_mem := fun cost c₀ ν B => (mixedSmallPoleRoom_spec cost c₀ ν B).2
  outerJet_eq := by
    intro r cost c₀ ν B u h hh
    unfold mixedSmallOuterJet
    convert reciprocalProductJet_eq_iteratedDeriv
      (Finset.univ \ mixedCollisionCluster cost c₀ ν)
      (fun j => ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + (((cost j).2 - B : ℚ) : ℂ) * h)
      (fun j hj => hh j (Finset.mem_sdiff.mp hj).2) u using 1
    congr 2
    funext w
    simp only [mixedOuterFactor]
    congr 1
    funext j
    ring
  outerJet_bound := fun cost c₀ ν B u h =>
    norm_reciprocalProductJet_le _ _ u
  component_analytic := by
    intro r cost c₀ ν B l k h hh
    have ha := analyticOnNhd_reciprocalProductJet
      (Finset.univ \ mixedCollisionCluster cost c₀ ν)
      (fun j => ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ))
      (fun j => (((cost j).2 - B : ℚ) : ℂ))
      (mixedSmallPoleRoom cost c₀ ν B)
      (fun z hz j hj => hz j (Finset.mem_sdiff.mp hj).2)
      ((mixedSlopeGroup cost c₀ ν B).card - 1 - l - k) h hh
    exact (analyticAt_const.mul ha).div_const
  component_taylor := mixedSmallResidueComponent_taylor
  laurent_eq := by
    intro r cost c₀ ν B l e
    unfold mixedSmallLaurentCoefficient mixedSeparatedCoefficient
    apply Finset.sum_congr rfl
    intro k hk
    split_ifs
    · exact mixedSmallResidueComponent_taylor cost c₀ ν B l k _
    · rfl
  residue_eq := mixedSmallRetainedCoefficient_residue

end Hilbert16.MixedLayers
