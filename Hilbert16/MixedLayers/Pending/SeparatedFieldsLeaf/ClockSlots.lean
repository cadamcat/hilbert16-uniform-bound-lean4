import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Private
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Regime
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoordinate
import Hilbert16.Retest.ArrayAlgebra
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

private abbrev germ_congr := @(existing% Hilbert16.MixedLayers.mlb_flagConstant_congr from Hilbert16.MixedLayers.Pending.MixedLeafBridge)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

theorem slot_inverseL (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    (X.baseRooms.presentation ν hν).flagEvaluation
        (fun y => y.1 ⟨X.baseRooms.size ν, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩) =
      flagMonomial m (F.coefficient (mixedLeadNode A)) *
        flagConstant m (fun t => (Real.exp (-D.background t (mixedLeadNode A)) : ℂ) /
          (mixedLeadCoeff A : ℂ)) := by
  have hexp : (X.baseRooms.presentation ν hν).exponent ⟨X.baseRooms.size ν, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩ =
      F.coefficient (mixedLeadNode A) := by
    simp [MixedSepChargeRooms.presentation, mixedSepExponent]
  have hfac : (fun t : Space n => (X.baseRooms.presentation ν hν).factor
        ⟨X.baseRooms.size ν, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩ (complexify t)) =ᶠ[nhds b]
      (fun t => (Real.exp (-D.background t (mixedLeadNode A)) : ℂ) / (mixedLeadCoeff A : ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds b X.baseExtension.radius_positive] with t ht
    simp only [MixedSepChargeRooms.presentation, mixedSepFactor, Fin.val_mk,
      lt_self_iff_false, dite_false, if_true]
    rw [X.baseExtension.real_agreement t ht]
    push_cast
    rfl
  rw [FlagPresentation.flagEvaluation_coordinate, hexp]
  congr 1
  exact germ_congr (m := m) hfac

theorem slot_inverseH (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    (X.baseRooms.presentation ν hν).flagEvaluation
        (fun y => y.1 ⟨X.baseRooms.size ν + 1 + m, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩) =
      flagMonomial m (F.coefficient (mixedDetuningNode A c₀)) *
        flagConstant m (fun t => (Real.exp (-D.background t (mixedDetuningNode A c₀)) : ℂ) /
          (mixedDetuningLeadCoeff A c₀ : ℂ)) := by
  have hexp : (X.baseRooms.presentation ν hν).exponent
        ⟨X.baseRooms.size ν + 1 + m, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩ = F.coefficient (mixedDetuningNode A c₀) := by
    simp [MixedSepChargeRooms.presentation, mixedSepExponent,
      show ¬ X.baseRooms.size ν + 1 + m < X.baseRooms.size ν by omega,
      show X.baseRooms.size ν + 1 + m ≠ X.baseRooms.size ν by omega]
  have hfac : (fun t : Space n => (X.baseRooms.presentation ν hν).factor
        ⟨X.baseRooms.size ν + 1 + m, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩ (complexify t)) =ᶠ[nhds b]
      (fun t => (Real.exp (-D.background t (mixedDetuningNode A c₀)) : ℂ) /
        (mixedDetuningLeadCoeff A c₀ : ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds b X.baseExtension.radius_positive] with t ht
    simp only [MixedSepChargeRooms.presentation, mixedSepFactor, Fin.val_mk,
      dif_neg (show ¬ X.baseRooms.size ν + 1 + m < X.baseRooms.size ν by omega),
      if_neg (show X.baseRooms.size ν + 1 + m ≠ X.baseRooms.size ν by omega),
      dif_neg (lt_irrefl _), if_true]
    rw [X.baseExtension.real_agreement t ht]
    push_cast
    rfl
  rw [FlagPresentation.flagEvaluation_coordinate, hexp]
  congr 1
  exact germ_congr (m := m) hfac

theorem slot_ratioL (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (l : Fin m) (hl : mixedLeadNode A < l) :
    (X.baseRooms.presentation ν hν).flagEvaluation
        (fun y => y.1 ⟨X.baseRooms.size ν + 1 + l.val, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩) =
      flagMonomial m (F.coefficient (mixedLeadNode A) - F.coefficient l) *
        flagConstant m (fun t => (Real.exp (D.background t l - D.background t (mixedLeadNode A)) : ℂ)) := by
  have hexp : (X.baseRooms.presentation ν hν).exponent
        ⟨X.baseRooms.size ν + 1 + l.val, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩ =
      F.coefficient (mixedLeadNode A) - F.coefficient l := by
    simp [MixedSepChargeRooms.presentation, mixedSepExponent, hl,
      show ¬ X.baseRooms.size ν + 1 + l.val < X.baseRooms.size ν by omega,
      show X.baseRooms.size ν + 1 + l.val ≠ X.baseRooms.size ν by omega,
      show X.baseRooms.size ν + 1 + l.val < X.baseRooms.size ν + 1 + m by omega]
  have hfac : (fun t : Space n => (X.baseRooms.presentation ν hν).factor
        ⟨X.baseRooms.size ν + 1 + l.val, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩ (complexify t)) =ᶠ[nhds b]
      (fun t => (Real.exp (D.background t l - D.background t (mixedLeadNode A)) : ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds b X.baseExtension.radius_positive] with t ht
    simp [MixedSepChargeRooms.presentation, mixedSepFactor, hl,
      show ¬ X.baseRooms.size ν + 1 + l.val < X.baseRooms.size ν by omega,
      show X.baseRooms.size ν + 1 + l.val ≠ X.baseRooms.size ν by omega,
      show X.baseRooms.size ν + 1 + l.val < X.baseRooms.size ν + 1 + m by omega,
      X.baseExtension.real_agreement t ht, ← Complex.ofReal_sub, Complex.ofReal_exp]
  rw [FlagPresentation.flagEvaluation_coordinate, hexp]
  congr 1
  exact germ_congr (m := m) hfac

theorem slot_ratioH (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (l : Fin m) (hl : mixedDetuningNode A c₀ < l) :
    (X.baseRooms.presentation ν hν).flagEvaluation
        (fun y => y.1 ⟨X.baseRooms.size ν + 2 + m + l.val, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩) =
      flagMonomial m (F.coefficient (mixedDetuningNode A c₀) - F.coefficient l) *
        flagConstant m (fun t => (Real.exp (D.background t l - D.background t (mixedDetuningNode A c₀)) : ℂ)) := by
  have hexp : (X.baseRooms.presentation ν hν).exponent
        ⟨X.baseRooms.size ν + 2 + m + l.val, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩ =
      F.coefficient (mixedDetuningNode A c₀) - F.coefficient l := by
    simp [MixedSepChargeRooms.presentation, mixedSepExponent, hl,
      show ¬ X.baseRooms.size ν + 2 + m + l.val < X.baseRooms.size ν by omega,
      show X.baseRooms.size ν + 2 + m + l.val ≠ X.baseRooms.size ν by omega,
      show ¬ X.baseRooms.size ν + 2 + m + l.val < X.baseRooms.size ν + 1 + m by omega,
      show X.baseRooms.size ν + 2 + m + l.val ≠ X.baseRooms.size ν + 1 + m by omega,
      show X.baseRooms.size ν + 2 + m + l.val < X.baseRooms.size ν + 2 + 2 * m by omega]
  have hfac : (fun t : Space n => (X.baseRooms.presentation ν hν).factor
        ⟨X.baseRooms.size ν + 2 + m + l.val, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩ (complexify t)) =ᶠ[nhds b]
      (fun t => (Real.exp (D.background t l - D.background t (mixedDetuningNode A c₀)) : ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds b X.baseExtension.radius_positive] with t ht
    simp [MixedSepChargeRooms.presentation, mixedSepFactor, hl,
      show ¬ X.baseRooms.size ν + 2 + m + l.val < X.baseRooms.size ν by omega,
      show X.baseRooms.size ν + 2 + m + l.val ≠ X.baseRooms.size ν by omega,
      show ¬ X.baseRooms.size ν + 2 + m + l.val < X.baseRooms.size ν + 1 + m by omega,
      show X.baseRooms.size ν + 2 + m + l.val ≠ X.baseRooms.size ν + 1 + m by omega,
      show X.baseRooms.size ν + 2 + m + l.val < X.baseRooms.size ν + 2 + 2 * m by omega,
      X.baseExtension.real_agreement t ht, ← Complex.ofReal_sub, Complex.ofReal_exp]
  rw [FlagPresentation.flagEvaluation_coordinate, hexp]
  congr 1
  exact germ_congr (m := m) hfac

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
