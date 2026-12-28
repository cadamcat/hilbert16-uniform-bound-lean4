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
import Hilbert16.MixedLayers.Pending.MixedChartPieces
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ClockSlots
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.LinearClock
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Regime
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Theta
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

private abbrev formal_h₀ := @(existing% Hilbert16.MixedLayers.mlb_formalScale_h0 from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev formal_ratio := @(existing% Hilbert16.MixedLayers.mlb_formalScale_ratio from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev formal_clock := @(existing% Hilbert16.MixedLayers.mlb_formalClock_eq from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev clock_coeff := @(existing% Hilbert16.MixedLayers.mlb_clockCoefficients_first from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev flag_congr := @(existing% Hilbert16.MixedLayers.mlb_flagConstant_congr from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev eval_scale := @(existing% Hilbert16.MixedLayers.mlb_flagEval_scale from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev sa_coord := @(existing% Hilbert16.MixedLayers.mlb_sa_coord from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev sa_mul := @(existing% Hilbert16.MixedLayers.mlb_sa_mul from Hilbert16.MixedLayers.Pending.MixedLeafBridge)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

theorem clock_remainder_flag (X : MixedSeparatedChart G c₀ word A) (j : Fin 2) :
    (flagConstant m (fun t => (X.baseData.clock j).value (complexify t)) : FlagArray m n b) =
      flagConstant m (fun t => (clockOrdinaryPart (A.clockExpression j) t : ℂ)) := by
  apply flag_congr
  filter_upwards [Metric.ball_mem_nhds b X.baseExtension.radius_positive] with t ht
  exact (X.baseData.clock j).real_agreement t ht

theorem clockL_unit (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    (X.baseRooms.presentation ν hν).SmallAnalytic
        (fun y => (mixedLeadCoeff A : ℂ) * (1 + mixedSepThetaL X.baseData (X.baseRooms.size ν) y)) ∧
      formalScale D (mixedLeadNode A) * (X.baseRooms.presentation ν hν).flagEvaluation
        (fun y => (mixedLeadCoeff A : ℂ) * (1 + mixedSepThetaL X.baseData (X.baseRooms.size ν) y)) =
        formalClock D (A.clockExpression 0) := by
  let P := X.baseRooms.presentation ν hν
  let h₀ : Fin P.count := ⟨X.baseRooms.size ν, by dsimp [P, MixedSepChargeRooms.presentation]; omega⟩
  let r : Fin m → Fin P.count := fun l =>
    ⟨X.baseRooms.size ν + 1 + l.val, by dsimp [P, MixedSepChargeRooms.presentation]; omega⟩
  have hInv : formalScale D (mixedLeadNode A) * P.flagEvaluation (fun y => y.1 h₀) *
      flagConstant m (fun _ => (clockCoefficients (A.clockExpression 0) (mixedLeadNode A) : ℂ)) = 1 := by
    rw [first_leading X, slot_inverseL X ν hν]
    exact formal_h₀ _ _ (mixedLeadCoeff_pos A).ne'
  have hRat : ∀ l, mixedLeadNode A < l →
      formalScale D (mixedLeadNode A) * P.flagEvaluation (fun y => y.1 (r l)) = formalScale D l := by
    intro l hl
    rw [slot_ratioL X ν hν l hl]
    exact formal_ratio _ _
  have hrc : ∀ l : Fin m,
      (if l = mixedLeadNode A then 0 else
        (clockCoefficients (A.clockExpression 0) l : ℂ) /
          (clockCoefficients (A.clockExpression 0) (mixedLeadNode A) : ℂ)) =
        (mixedRatioCoeff A l : ℂ) := by
    intro l
    rw [first_leading X]
    by_cases hl : l = mixedLeadNode A
    · simp [hl, mixedRatioCoeff]
    · simp only [mixedRatioCoeff, if_neg hl, Complex.ofReal_div]
      rw [clock_coeff]
  have hunit : linearClockUnit P (clockCoefficients (A.clockExpression 0)) (mixedLeadNode A)
      (X.baseData.clock 0).value h₀ r =
      fun y => (mixedLeadCoeff A : ℂ) * (1 + mixedSepThetaL X.baseData (X.baseRooms.size ν) y) := by
    funext y
    dsimp only [linearClockUnit]
    simp only [hrc]
    rw [first_leading X]
    unfold mixedSepThetaL
    dsimp [h₀, r]
    simp only [add_assoc]
    rfl
  have hlin := linearClockUnit_eval P (clockCoefficients (A.clockExpression 0)) (mixedLeadNode A)
    (X.baseData.clock 0).value h₀ r (isOpen_mixedChartData_ordinaryDomain X.baseData)
    (germ_mem_mixedChartData_ordinaryDomain X.baseData)
    (fun w hw => (X.baseData.clock 0).analytic w hw.1.1.2)
    (by rw [first_leading X]; exact (mixedLeadCoeff_pos A).ne') (X.clock_lead 0) hInv hRat
  rw [hunit] at hlin
  refine ⟨hlin.1, hlin.2.trans ?_⟩
  rw [clock_remainder_flag X 0]
  exact (formal_clock (A.clockExpression 0)).symm

theorem inverseL_eval (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    (X.baseRooms.presentation ν hν).flagEvaluation
      (fun y => y.1 ⟨X.baseRooms.size ν, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩ *
        (1 + mixedSepThetaL X.baseData (X.baseRooms.size ν) y)⁻¹) =
      Ring.inverse (formalClock D (A.clockExpression 0)) := by
  let P := X.baseRooms.presentation ν hν
  have hθ := thetaL_pair X ν hν
  have hs := sa_mul P (sa_coord P ⟨X.baseRooms.size ν, by dsimp [P, MixedSepChargeRooms.presentation]; omega⟩) hθ.2.1
  have he : formalClock D (A.clockExpression 0) * P.flagEvaluation
      (fun y => y.1 ⟨X.baseRooms.size ν, by dsimp [P, MixedSepChargeRooms.presentation]; omega⟩ *
        (1 + mixedSepThetaL X.baseData (X.baseRooms.size ν) y)⁻¹) = 1 := by
    rw [← (clockL_unit X ν hν).2,
      eval_scale P (mixedLeadCoeff A : ℂ) hθ.1,
      P.flagEvaluation_mul (sa_coord P _) hθ.2.1]
    calc
      _ = (formalScale D (mixedLeadNode A) * P.flagEvaluation
          (fun y => y.1 ⟨X.baseRooms.size ν, by dsimp [P, MixedSepChargeRooms.presentation]; omega⟩) *
          flagConstant m (fun _ => (mixedLeadCoeff A : ℂ))) *
        (P.flagEvaluation (fun y => 1 + mixedSepThetaL X.baseData (X.baseRooms.size ν) y) *
          P.flagEvaluation (fun y => (1 + mixedSepThetaL X.baseData (X.baseRooms.size ν) y)⁻¹)) := by ring
      _ = 1 := by
        rw [slot_inverseL X ν hν, formal_h₀ _ _ (mixedLeadCoeff_pos A).ne', hθ.2.2, one_mul]
  have hu := IsUnit.of_mul_eq_one _ he
  calc
    _ = Ring.inverse (formalClock D (A.clockExpression 0)) *
      (formalClock D (A.clockExpression 0) * P.flagEvaluation
        (fun y => y.1 ⟨X.baseRooms.size ν, by dsimp [P, MixedSepChargeRooms.presentation]; omega⟩ *
          (1 + mixedSepThetaL X.baseData (X.baseRooms.size ν) y)⁻¹)) := by
      rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    _ = _ := by rw [he, mul_one]

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
