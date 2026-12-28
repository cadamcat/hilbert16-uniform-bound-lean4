import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.DirectionalCauchy
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.DirectionalIdentities
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.EmptyIdentity
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.GroupedRemainder
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighNormalDomain
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.LowChargeCalculus
import Hilbert16.MixedLayers.Rooms
/-! # Local word identities for the analytic grouped remainder -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def remainderIdentityDomain {S : MixedSpec} (G : MixedTreeCoefficients S)
    (c₀ A δ : ℝ) (σ : ℕ) : Set ((ℂ × ℂ) × MixedCoefficientPoint S) :=
  (highNormalClockDomain c₀ A δ σ ×ˢ mixedCoefficientBox S
    (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
      (2 * (mixedTreeSize G).parameterRadius)) ∩ {q | q.1.2 - (c₀ : ℂ) * q.1.1 ≠ 0}

theorem remainderIdentityDomain_isOpen {S : MixedSpec} (G : MixedTreeCoefficients S)
    (c₀ A δ : ℝ) (σ : ℕ) : IsOpen (remainderIdentityDomain G c₀ A δ σ) :=
  ((highNormalClockDomain_isOpen c₀ A δ σ).prod (coefficientBox_isOpen _ _ _ _)).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)

theorem remainder_word_identity_on_open {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ}
    (P : MixedComparablePassage G c₀) (N : ℝ)
    (U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)) (hU : IsOpen U)
    (hP : U ⊆ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius))
    (hlow : AnalyticOnNhd ℂ (lowChargeJet C c₀ N []) U)
    (hjets : ∀ word : List (Fin a), EqOn
      (directionalJet (fun j => mixedDirection (C.layout (Pi.single j 1))) word (lowChargeJet C c₀ N []))
      (lowChargeJet C c₀ N word) U)
    (hid : EqOn (fun q => P.output q.1 q.2 - lowChargeJet C c₀ N [] q)
      (groupedRemainder S c₀ N) U) (word : List (Fin a)) :
    EqOn (fun q => mixedComplexJet P C word q - lowChargeJet C c₀ N word q)
      (directionalJet (fun j => mixedDirection (C.layout (Pi.single j 1))) word
        (groupedRemainder S c₀ N)) U := by
  intro q hq
  have hh := directionalJet_congr
    (v := fun j => mixedDirection (C.layout (Pi.single j 1))) hU hid word hq
  have hs := directionalJet_sub
    (v := fun j => mixedDirection (C.layout (Pi.single j 1))) hU (P.analytic.mono hP) hlow word hq
  change directionalJet (fun j => mixedDirection (C.layout (Pi.single j 1))) word
    (fun x => Function.uncurry P.output x - lowChargeJet C c₀ N [] x) q = _ at hh
  rw [hs] at hh
  dsimp only at hh
  rw [← mixedComplexJet_eq_directionalJet P C word, hjets word hq] at hh
  exact hh

end Hilbert16.MixedLayers.MixedSepExpansion
