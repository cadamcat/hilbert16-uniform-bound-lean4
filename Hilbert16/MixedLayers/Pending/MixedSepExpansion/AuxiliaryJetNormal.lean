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
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryAnalytic
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryDerivative
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ChargeTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.JetCoefficientAnalytic
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.JetInvariants
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalFamily
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedComplexRecipe
/-! # Normal convergence of all auxiliary recipe jets from the seed family -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem auxiliary_jet_normal_of_seed {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (U : Set (AuxiliaryPoint S))
    (hL : ∀ q ∈ U, q.1 3 ≠ 0) (hH : ∀ q ∈ U, q.1 5 ≠ 0)
    (hbox : ∀ q ∈ U, q.2 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius))
    (hseed : NormallySummableOn (auxiliaryChargeTerm (mixedSeparatedComplexRecipe S c₀) c₀ ν) U)
    (word : List (Fin a)) :
    NormallySummableOn (auxiliaryChargeTerm
      (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν) U := by
  induction word with
  | nil => exact hseed
  | cons j rest ih =>
    let R := MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)
    let v := C.layout (Pi.single j 1)
    have hana : ∀ p, AnalyticOnNhd ℂ (auxiliaryChargeTerm R c₀ ν p) U := by
      intro p q hq
      exact auxiliaryChargeTerm_analyticAt R c₀ ν p q (hL q hq) (hH q hq)
        (jet_coefficient_analytic G C hc₀ hrates hfast rest p q.2 (hbox q hq))
    apply normallySummable_numbered_derivatives ih hana
      (auxiliaryDirection c₀ v.1 v.2.1 (mixedDirection v).2)
    intro p k q hq
    apply line_derivative_eq_fderiv (hana p q hq).differentiableAt
    exact auxiliaryChargeTerm_hasDerivAt (jet_independent C c₀ rest)
      (jet_second_clock C c₀ rest) c₀ ν v.1 v.2.1 (mixedDirection v).2 p k q
      (jet_slope C c₀ rest p) (hL q hq) (hH q hq)
      (jet_coefficient_analytic G C hc₀ hrates hfast rest p q.2 (hbox q hq)).differentiableAt

theorem charge_jet_normal_of_auxiliary {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (c₀ ν : ℝ) (word : List (Fin a))
    (U : Set (AuxiliaryPoint S))
    (hf : NormallySummableOn (auxiliaryChargeTerm
      (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν) U) :
    NormallySummableOn (chargeTerm (MixedComplexRecipe.jet C word
      (mixedSeparatedComplexRecipe S c₀)) c₀ ν) (auxiliaryPoint c₀ ⁻¹' U) := by
  have hh := hf.comp (auxiliaryPoint_continuous c₀)
  intro q hq
  obtain ⟨r, hr, hsub, u, hu, hb⟩ := hh q hq
  refine ⟨r, hr, hsub, u, hu, ?_⟩
  intro p y hy
  rw [chargeTerm_eq_auxiliary (jet_second_clock C c₀ word)]
  exact hb p y hy

end Hilbert16.MixedLayers.MixedSepExpansion
