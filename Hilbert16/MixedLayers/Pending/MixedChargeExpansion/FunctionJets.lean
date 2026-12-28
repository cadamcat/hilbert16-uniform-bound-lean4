import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ChargeJetCalculus
import Hilbert16.MixedLayers.Pending.TreeCountable
/-! # Word jets of analytic functions and actual charge functions -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

def functionJet {S : MixedSpec} {d : ℕ} {K : ScalarKernel d} (C : MixedCertificate K S) :
    List (Fin d) → (((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ) →
      ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ
  | [],f => f
  | j :: rest,f => fun z => fderiv ℂ (functionJet C rest f) z (mixedDirection (C.layout (Pi.single j 1)))

theorem functionJet_analytic {S : MixedSpec} {d : ℕ} {K : ScalarKernel d}
    (C : MixedCertificate K S) (word : List (Fin d))
    (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ) (U : Set ((ℂ × ℂ) × MixedCoefficientPoint S))
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (functionJet C word f) U := by
  induction word with
  | nil => exact hf
  | cons j rest ih =>
    exact ((ContinuousLinearMap.apply ℂ ℂ (mixedDirection (C.layout (Pi.single j 1)))).analyticOnNhd Set.univ).comp
      ih.fderiv (fun _ _ => Set.mem_univ _)

theorem functionJet_eq_mixedComplexJet {S : MixedSpec} {d : ℕ} {K : ScalarKernel d}
    (C : MixedCertificate K S) {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (P : MixedComparablePassage G c₀) (word : List (Fin d)) :
    functionJet C word (Function.uncurry P.output) = mixedComplexJet P C word := by
  induction word with
  | nil => rfl
  | cons j rest ih => simp only [functionJet, mixedComplexJet, ih]

/-- Equality near every point of an open set is preserved under word jets. -/
theorem functionJet_congr {S : MixedSpec} {d : ℕ} {K : ScalarKernel d}
    (C : MixedCertificate K S) (word : List (Fin d))
    {f g : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ}
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} (hU : IsOpen U) (hfg : EqOn f g U) :
    EqOn (functionJet C word f) (functionJet C word g) U := by
  induction word with
  | nil => exact hfg
  | cons j rest ih =>
    intro z hz
    have he : functionJet C rest f =ᶠ[𝓝 z] functionJet C rest g :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => ih hw)
    change fderiv ℂ (functionJet C rest f) z _ = fderiv ℂ (functionJet C rest g) z _
    rw [he.fderiv_eq]

/-- The analytic charge calculus identifies every word jet with its numbered recipe. -/
theorem functionJet_charge_eq {S : MixedSpec} {d : ℕ} {K : ScalarKernel d}
    (C : MixedCertificate K S) (c₀ ν : ℝ) (U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)) (hU : IsOpen U)
    (hcal : ∀ word : List (Fin d), ∀ z ∈ U, ∀ j : Fin d,
      fderiv ℂ (mixedChargeFunction (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν) z
          (mixedDirection (C.layout (Pi.single j 1))) =
        mixedChargeFunction (MixedComplexRecipe.jet C (j :: word) (mixedComparableComplexRecipe S c₀)) c₀ ν z)
    (word : List (Fin d)) :
    EqOn (functionJet C word (mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν))
      (mixedChargeFunction (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν) U := by
  induction word with
  | nil => intro z hz; rfl
  | cons j rest ih =>
    intro z hz
    have he : functionJet C rest (mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν) =ᶠ[𝓝 z]
        mixedChargeFunction (MixedComplexRecipe.jet C rest (mixedComparableComplexRecipe S c₀)) c₀ ν :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => ih hw)
    change fderiv ℂ (functionJet C rest _) z _ = _
    rw [he.fderiv_eq]
    exact hcal rest z hz j

theorem exists_charge_word_jets {S : MixedSpec} {d : ℕ} {K : ScalarKernel d}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ Hb : ℝ, 1 ≤ Hb → ∀ word : List (Fin d),
      AnalyticOnNhd ℂ (mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν) (chargeJetDomain G c₀ Hb τ) ∧
      EqOn (functionJet C word (mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν))
        (mixedChargeFunction (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν)
        (chargeJetDomain G c₀ Hb τ) := by
  obtain ⟨τ,hτ,hcal⟩ := exists_charge_jet_calculus G C hc₀ hrates hfast ν hν
  refine ⟨τ,hτ,fun Hb hHb word => ⟨fun z hz => (hcal [] Hb hHb z hz).1, ?_⟩⟩
  exact functionJet_charge_eq C c₀ ν _ (chargeJetDomain_open G c₀ Hb τ)
    (fun word z hz => (hcal word Hb hHb z hz).2) word

end Hilbert16.MixedLayers.MixedChargeExpansion
