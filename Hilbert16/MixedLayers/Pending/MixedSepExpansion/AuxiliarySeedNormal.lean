import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryAnalytic
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryDomain
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryJetNormal
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryNumbering
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryResidueNormal
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ChargeTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.JetCoefficientAnalytic
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalFamily
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalFinite
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # Normal convergence of every actual numbered separated jet -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem auxiliarySeedFreeTerm_normal {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν r : ℝ) :
    NormallySummableOn (auxiliarySeedFreeTerm S c₀ ν) (auxiliaryDomain G r) := by
  classical
  apply normallySummableOn_finite_support (auxiliaryDomain_isOpen G r)
    {mixedSeparatedNumbering S c₀ none}
  · intro p
    change ContinuousOn (fun q : AuxiliaryPoint S =>
      if p = mixedSeparatedNumbering S c₀ none then
        auxiliaryChargeTerm (mixedSeparatedComplexRecipe S c₀) c₀ ν p q else 0) (auxiliaryDomain G r)
    by_cases hp : p = mixedSeparatedNumbering S c₀ none
    · simp only [auxiliarySeedFreeTerm, hp, if_true]
      intro q hq
      exact (auxiliaryChargeTerm_analyticAt _ c₀ ν _ q hq.1 hq.2.1
        (jet_coefficient_analytic G C hc₀ hrates hfast [] _ q.2 hq.2.2.2)).continuousAt.continuousWithinAt
    · simp only [auxiliarySeedFreeTerm, hp, if_false]
      exact continuousOn_const
  · intro p hp q
    have hp' : p ≠ mixedSeparatedNumbering S c₀ none := by simpa only [Finset.mem_singleton] using hp
    exact if_neg hp'

theorem exists_auxiliary_seed_normal {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) :
    ∃ r : ℝ, 0 < r ∧ NormallySummableOn
      (auxiliaryChargeTerm (mixedSeparatedComplexRecipe S c₀) c₀ ν) (auxiliaryDomain G r) := by
  classical
  by_cases hν : ν ∈ mixedTreeChargeSet S c₀
  · let μ : mixedTreeChargeSet S c₀ := ⟨ν, hν⟩
    obtain ⟨r, hr, hres⟩ := exists_auxiliary_residue_normal G hc₀ hrates hfast μ
    have ht := auxiliarySeedTreeTerm_normal c₀ μ (auxiliaryDomain G r) hres
    have hf := auxiliarySeedFreeTerm_normal G C hc₀ hrates hfast ν r
    exact ⟨r, hr, (ht.add hf).congr (auxiliarySeed_split S c₀ ν)⟩
  · have hf := auxiliarySeedFreeTerm_normal G C hc₀ hrates hfast ν 1
    refine ⟨1, one_pos, hf.congr ?_⟩
    intro p q
    have hh := auxiliarySeed_split S c₀ ν p q
    rw [auxiliarySeedTreeTerm_zero_of_not_mem c₀ ν hν, zero_add] at hh
    exact hh

theorem exists_auxiliary_jet_normal {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ word : List (Fin a), NormallySummableOn (auxiliaryChargeTerm
      (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν) (auxiliaryDomain G r) := by
  obtain ⟨r, hr, hseed⟩ := exists_auxiliary_seed_normal G C hc₀ hrates hfast ν
  exact ⟨r, hr, fun word => auxiliary_jet_normal_of_seed G C hc₀ hrates hfast ν
    (auxiliaryDomain G r) (fun q hq => hq.1) (fun q hq => hq.2.1)
      (fun q hq => hq.2.2.2) hseed word⟩

def chargeNormalDomain {S : MixedSpec} (G : MixedTreeCoefficients S) (c₀ r : ℝ) :
    Set ((ℂ × ℂ) × MixedCoefficientPoint S) := auxiliaryPoint c₀ ⁻¹' auxiliaryDomain G r

theorem chargeNormalDomain_iff {S : MixedSpec} (G : MixedTreeCoefficients S) (c₀ r : ℝ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) :
    q ∈ chargeNormalDomain G c₀ r ↔ q.1.1 ≠ 0 ∧ q.1.2 - (c₀ : ℂ) * q.1.1 ≠ 0 ∧
      ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ < r * ‖q.1.1‖ ∧
      q.2 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) := by
  rfl

theorem chargeNormalDomain_isOpen {S : MixedSpec} (G : MixedTreeCoefficients S) (c₀ r : ℝ) :
    IsOpen (chargeNormalDomain G c₀ r) :=
  (auxiliaryDomain_isOpen G r).preimage (auxiliaryPoint_continuous c₀)

theorem exists_charge_jet_normal {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ word : List (Fin a), NormallySummableOn (chargeTerm
      (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν) (chargeNormalDomain G c₀ r) := by
  obtain ⟨r, hr, hnormal⟩ := exists_auxiliary_jet_normal G C hc₀ hrates hfast ν
  exact ⟨r, hr, fun word => charge_jet_normal_of_auxiliary C c₀ ν word _ (hnormal word)⟩

end Hilbert16.MixedLayers.MixedSepExpansion
