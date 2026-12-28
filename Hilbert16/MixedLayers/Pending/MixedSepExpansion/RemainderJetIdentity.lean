import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliarySeedNormal
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ClockDomain
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.DirectionalCauchy
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.EmptyIdentity
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.GroupedRemainder
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighNormalDomain
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighRemainder
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.LowChargeCalculus
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.LowChargeSum
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.RemainderIdentityDomain
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedComplexRecipe
/-! # Identifying the separated recipe jets with the grouped remainder -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem exists_remainder_jet_identity {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (C : MixedCertificate K S)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (P : MixedComparablePassage G c₀) (N : ℝ) (σ : ℕ) (hN : 0 < N) :
    ∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ ∀ word : List (Fin a),
      EqOn (fun q => mixedComplexJet P C word q - lowChargeJet C c₀ N word q)
        (directionalJet (fun j => mixedDirection (C.layout (Pi.single j 1))) word
          (groupedRemainder S c₀ N)) (remainderIdentityDomain G c₀ A δ σ) := by
  obtain ⟨Ag, δg, M, hAg, hδg, _, _, hhigh⟩ :=
    exists_grouped_remainder_bound G Q hc₀ hrates hfast N 1 σ hN one_pos
  obtain ⟨Al, δl, hδl, hlow⟩ := exists_low_charge_sum_identity G hc₀ hrates hfast N
  obtain ⟨B, δp, hδp, hPdom⟩ := exists_polynomial_comparable_domain
    c₀ P.threshold P.slope P.ratioRadius P.slope_positive P.ratioRadius_positive σ
  obtain ⟨r, hr, hlowana, hjets⟩ := exists_low_charge_jet_calculus G C hc₀ hrates hfast N
  let A := max Ag (max Al B)
  let δ := min δg (min δl (min δp r))
  have hA : 1 ≤ A := hAg.trans (le_max_left _ _)
  have hAg' : Ag ≤ A := le_max_left _ _
  have hAl' : Al ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hB' : B ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hδg' : δ ≤ δg := min_le_left _ _
  have hδl' : δ ≤ δl := (min_le_right _ _).trans (min_le_left _ _)
  have hδp' : δ ≤ δp := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδr' : δ ≤ r := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let U := remainderIdentityDomain G c₀ A δ σ
  have hrealpos (q : (ℂ × ℂ) × MixedCoefficientPoint S) (hq : q ∈ U) : 0 ≤ q.1.1.re := by
    have hh := hq.1.1.1
    linarith
  have hnorm (q : (ℂ × ℂ) × MixedCoefficientPoint S) (hq : q ∈ U) {d : ℝ} (hd : δ ≤ d) :
      ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ < d * ‖q.1.1‖ :=
    hq.1.1.2.2.1.trans_le (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have hreal (q : (ℂ × ℂ) × MixedCoefficientPoint S) (hq : q ∈ U) {d : ℝ} (hd : δ ≤ d) :
      |(q.1.2 - (c₀ : ℂ) * q.1.1).re| < d * q.1.1.re :=
    hq.1.1.2.2.2.trans_le (mul_le_mul_of_nonneg_right hd (hrealpos q hq))
  have hpass : U ⊆ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) := by
    intro q hq
    exact ⟨hPdom q.1 (hB'.trans hq.1.1.1.le) hq.1.1.2.1.le
      (hnorm q hq hδp').le (hreal q hq hδp').le, hq.1.2⟩
  have hgroup (q : (ℂ × ℂ) × MixedCoefficientPoint S) (hq : q ∈ U) :
      q ∈ highNormalClockDomain c₀ Ag δg σ ×ˢ mixedCoefficientBox S
        (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
          (2 * (mixedTreeSize G).parameterRadius) :=
    ⟨⟨hAg'.trans_lt hq.1.1.1, hq.1.1.2.1, hnorm q hq hδg', hreal q hq hδg'⟩, hq.1.2⟩
  have hcharge : U ⊆ chargeNormalDomain G c₀ r := by
    intro q hq
    apply (chargeNormalDomain_iff G c₀ r q).mpr
    refine ⟨?_, hq.2, hnorm q hq hδr', hq.1.2⟩
    intro hz
    have hh : A < q.1.1.re := hq.1.1.1
    rw [hz, Complex.zero_re] at hh
    linarith
  have hid : EqOn (fun q => P.output q.1 q.2 - lowChargeJet C c₀ N [] q)
      (groupedRemainder S c₀ N) U := by
    intro q hq
    have hs := (hhigh q (hgroup q hq)).1
    have hl := hlow q hq.1.2 (hAl'.trans hq.1.1.1.le) hq.2 (hnorm q hq hδl').le
    exact output_sub_low_eq_high G P N q (hpass hq).1 hq.1.2 hs hl
  refine ⟨A, δ, hA, lt_min hδg (lt_min hδl (lt_min hδp hr)), ?_⟩
  intro word
  exact remainder_word_identity_on_open G C P N U (remainderIdentityDomain_isOpen G c₀ A δ σ)
    hpass ((hlowana []).mono hcharge) (fun word q hq => hjets word (hcharge hq)) hid word

end Hilbert16.MixedLayers.MixedSepExpansion
