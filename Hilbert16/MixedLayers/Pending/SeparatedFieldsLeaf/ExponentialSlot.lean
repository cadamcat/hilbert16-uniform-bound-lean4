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
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ExponentialMonomial
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Regime
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoordinate
import Hilbert16.Retest.ArrayAlgebra
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

private abbrev flag_congr := @(existing% Hilbert16.MixedLayers.mlb_flagConstant_congr from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev clock_at := @(existing% Hilbert16.MixedLayers.mlb_analyticAt_clockOrdinaryPart from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev bg_at := @(existing% Hilbert16.MixedLayers.mlb_bg_analytic from Hilbert16.MixedLayers.Pending.MixedLeafBridge)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

theorem slot_exponential (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hpos : ν ≠ 0) (j : Fin (X.baseRooms.size ν)) :
    (X.baseRooms.presentation ν hν).flagEvaluation
        (fun y => y.1 ⟨j.val, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩) =
      exponentialMonomial
        (ν • clockCoefficients (A.clockExpression 0) + ((X.baseRooms.dec ν j).1 : ℝ) • mixedDetuningCoeff A c₀ -
          ((X.baseRooms.dec ν j).2.1 : ℝ) • F.coefficient (mixedLeadNode A) -
          ((X.baseRooms.dec ν j).2.2 : ℝ) • (F.coefficient (mixedLeadNode A) - F.coefficient (mixedDetuningNode A c₀)))
        (fun t => ((X.baseRooms.dec ν j).2.1 : ℝ) * D.background t (mixedLeadNode A) +
          ((X.baseRooms.dec ν j).2.2 : ℝ) * (D.background t (mixedLeadNode A) - D.background t (mixedDetuningNode A c₀)) -
          ν * clockOrdinaryPart (A.clockExpression 0) t -
          ((X.baseRooms.dec ν j).1 : ℝ) *
            (clockOrdinaryPart (A.clockExpression 1) t - c₀ * clockOrdinaryPart (A.clockExpression 0) t)) := by
  rw [FlagPresentation.flagEvaluation_coordinate]
  have hexp : (X.baseRooms.presentation ν hν).exponent
        ⟨j.val, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩ =
      ν • clockCoefficients (A.clockExpression 0) + ((X.baseRooms.dec ν j).1 : ℝ) • mixedDetuningCoeff A c₀ -
        ((X.baseRooms.dec ν j).2.1 : ℝ) • F.coefficient (mixedLeadNode A) -
        ((X.baseRooms.dec ν j).2.2 : ℝ) • (F.coefficient (mixedLeadNode A) - F.coefficient (mixedDetuningNode A c₀)) := by
    simp [MixedSepChargeRooms.presentation, mixedSepExponent, j.isLt, hpos]
  rw [hexp]
  unfold exponentialMonomial
  congr 1
  apply flag_congr
  filter_upwards [Metric.ball_mem_nhds b X.baseExtension.radius_positive] with t ht
  simp only [MixedSepChargeRooms.presentation, mixedSepFactor, Fin.val_mk,
    dif_pos j.isLt, if_neg hpos]
  unfold mixedSepDetuningOrdinary
  simp only [X.baseExtension.real_agreement t ht,
    (X.baseData.clock 0).real_agreement t ht, (X.baseData.clock 1).real_agreement t ht]
  push_cast
  rfl

theorem slot_Q (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hpos : ν ≠ 0) (j : Fin (X.baseRooms.size ν)) :
    (X.baseRooms.presentation ν hν).flagEvaluation
        (fun y => y.1 ⟨j.val, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩) =
      formalDecayRate D (A.clockExpression 0) (ν - ((X.baseRooms.dec ν j).1 : ℝ) * c₀) *
        formalDecayRate D (A.clockExpression 1) ((X.baseRooms.dec ν j).1 : ℝ) *
        formalScale D (mixedLeadNode A) ^ (X.baseRooms.dec ν j).2.1 *
        (formalScale D (mixedLeadNode A) * scaleInverse D (mixedDetuningNode A c₀)) ^ (X.baseRooms.dec ν j).2.2 := by
  rw [slot_exponential X ν hν hpos j, formalDecay_exponential, formalDecay_exponential]
  simp only [formalScale_exponential, scaleInverse]
  rw [exponentialMonomial_clock_product _ _ _ _
    (f := fun t => -((ν - ((X.baseRooms.dec ν j).1 : ℝ) * c₀) * clockOrdinaryPart (A.clockExpression 0) t))
    (g := fun t => -(((X.baseRooms.dec ν j).1 : ℝ) * clockOrdinaryPart (A.clockExpression 1) t))
    (B := fun t => D.background t (mixedLeadNode A))
    (BH := fun t => D.background t (mixedDetuningNode A c₀))
    (analyticAt_const.mul (clock_at (A.clockExpression 0))).neg
    (analyticAt_const.mul (clock_at (A.clockExpression 1))).neg
    (bg_at (mixedLeadNode A)) (bg_at (mixedDetuningNode A c₀))
    (X.baseRooms.dec ν j).2.1 (X.baseRooms.dec ν j).2.2]
  congr 1
  · unfold mixedDetuningCoeff
    module
  · funext t
    ring

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
