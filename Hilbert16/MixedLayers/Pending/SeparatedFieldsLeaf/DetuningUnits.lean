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
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ClockUnits
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.LinearClock
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Regime
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Theta
import Hilbert16.MixedLayers.Pending.SeparatedRecipeSummable
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

private abbrev formal_h₀ := @(existing% Hilbert16.MixedLayers.mlb_formalScale_h0 from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev formal_ratio := @(existing% Hilbert16.MixedLayers.mlb_formalScale_ratio from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev formal_sub := @(existing% Hilbert16.MixedLayers.sep_formalClock_sub from Hilbert16.MixedLayers.Pending.SeparatedRecipeSummable)
private abbrev flag_mul := @(existing% Hilbert16.MixedLayers.mlb_flagConstant_mul from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev clock_at := @(existing% Hilbert16.MixedLayers.mlb_analyticAt_clockOrdinaryPart from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev flag_congr := @(existing% Hilbert16.MixedLayers.mlb_flagConstant_congr from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev eval_scale := @(existing% Hilbert16.MixedLayers.mlb_flagEval_scale from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev sa_coord := @(existing% Hilbert16.MixedLayers.mlb_sa_coord from Hilbert16.MixedLayers.Pending.MixedLeafBridge)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

private theorem flag_sub {f g : Space n → ℂ} (hf : AnalyticAt ℝ f b) (hg : AnalyticAt ℝ g b) :
    (flagConstant m f : FlagArray m n b) - flagConstant m g = flagConstant m (fun t => f t - g t) := by
  unfold flagConstant
  rw [← map_sub]
  congr 1
  unfold ordinaryGermAt
  have hfg : AnalyticAt ℝ (fun t => f t - g t) b := hf.sub hg
  rw [dif_pos hf, dif_pos hg, dif_pos hfg]
  rfl

theorem detuning_leading (X : MixedSeparatedChart G c₀ word A) :
    mixedDetuningCoeff A c₀ (mixedDetuningNode A c₀) = mixedDetuningLeadCoeff A c₀ := by
  unfold mixedDetuningLeadCoeff leadValue
  rw [detuning_index X]
  rfl

theorem formal_detuning_linear (X : MixedSeparatedChart G c₀ word A) :
    formalDetuning A c₀ =
      (∑ l, flagConstant m (fun _ => (mixedDetuningCoeff A c₀ l : ℂ)) * formalScale D l) +
        flagConstant m (fun t => mixedSepDetuningOrdinary X.baseData c₀ (complexify t)) := by
  let r₀ := (mixed_first_clock_primary A).choose
  have hr₀ : A.clockExpression 0 = .primary r₀ := (mixed_first_clock_primary A).choose_spec
  obtain ⟨r₁, hr₁⟩ : ∃ r, A.clockExpression 1 = .primary r := by
    cases h : A.clockExpression 1 with
    | primary r => exact ⟨r, rfl⟩
    | ordinary v =>
      have hp := A.large_clock_regime.2.1
      rw [h] at hp
      exact False.elim hp
  have hlinear : formalDetuning A c₀ =
      (∑ l, flagConstant m (fun _ => (mixedDetuningCoeff A c₀ l : ℂ)) * formalScale D l) +
        (flagConstant m (fun t => (clockOrdinaryPart (A.clockExpression 1) t : ℂ)) -
          flagConstant m (fun _ => (c₀ : ℂ)) *
            flagConstant m (fun t => (clockOrdinaryPart (A.clockExpression 0) t : ℂ))) := by
    unfold formalDetuning mixedDetuningCoeff
    rw [hr₁, hr₀]
    exact formal_sub A.primary r₁ r₀ c₀
  rw [hlinear]
  congr 1
  have hL : AnalyticAt ℝ (fun t => (clockOrdinaryPart (A.clockExpression 0) t : ℂ)) b :=
    (Complex.ofRealCLM.analyticAt _).comp (clock_at (A.clockExpression 0))
  have hW : AnalyticAt ℝ (fun t => (clockOrdinaryPart (A.clockExpression 1) t : ℂ)) b :=
    (Complex.ofRealCLM.analyticAt _).comp (clock_at (A.clockExpression 1))
  rw [flag_mul (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => (c₀ : ℂ)) b) hL]
  have hprod : AnalyticAt ℝ (fun t => (c₀ : ℂ) * (clockOrdinaryPart (A.clockExpression 0) t : ℂ)) b :=
    analyticAt_const.mul hL
  rw [flag_sub (m := m) (f := fun t => (clockOrdinaryPart (A.clockExpression 1) t : ℂ))
    (g := fun t => (c₀ : ℂ) * (clockOrdinaryPart (A.clockExpression 0) t : ℂ)) hW hprod]
  apply flag_congr
  filter_upwards [Metric.ball_mem_nhds b X.baseExtension.radius_positive] with t ht
  unfold mixedSepDetuningOrdinary
  rw [(X.baseData.clock 0).real_agreement t ht, (X.baseData.clock 1).real_agreement t ht]

theorem clockH_unit (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    (X.baseRooms.presentation ν hν).SmallAnalytic
        (fun y => (mixedDetuningLeadCoeff A c₀ : ℂ) * (1 + mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) y)) ∧
      formalScale D (mixedDetuningNode A c₀) * (X.baseRooms.presentation ν hν).flagEvaluation
        (fun y => (mixedDetuningLeadCoeff A c₀ : ℂ) * (1 + mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) y)) =
        formalDetuning A c₀ := by
  let P := X.baseRooms.presentation ν hν
  let h₀ : Fin P.count := ⟨X.baseRooms.size ν + 1 + m, by dsimp [P, MixedSepChargeRooms.presentation]; omega⟩
  let r : Fin m → Fin P.count := fun l =>
    ⟨X.baseRooms.size ν + 2 + m + l.val, by dsimp [P, MixedSepChargeRooms.presentation]; omega⟩
  have hInv : formalScale D (mixedDetuningNode A c₀) * P.flagEvaluation (fun y => y.1 h₀) *
      flagConstant m (fun _ => (mixedDetuningCoeff A c₀ (mixedDetuningNode A c₀) : ℂ)) = 1 := by
    rw [detuning_leading X, slot_inverseH X ν hν]
    exact formal_h₀ _ _ X.detuning_coeff
  have hRat : ∀ l, mixedDetuningNode A c₀ < l →
      formalScale D (mixedDetuningNode A c₀) * P.flagEvaluation (fun y => y.1 (r l)) = formalScale D l := by
    intro l hl
    rw [slot_ratioH X ν hν l hl]
    exact formal_ratio _ _
  have hrc : ∀ l : Fin m,
      (if l = mixedDetuningNode A c₀ then 0 else
        (mixedDetuningCoeff A c₀ l : ℂ) /
          (mixedDetuningCoeff A c₀ (mixedDetuningNode A c₀) : ℂ)) =
        (mixedDetuningRatioCoeff A c₀ l : ℂ) := by
    intro l
    rw [detuning_leading X]
    by_cases hl : l = mixedDetuningNode A c₀ <;>
      simp [mixedDetuningRatioCoeff, hl]
  have hunit : linearClockUnit P (mixedDetuningCoeff A c₀) (mixedDetuningNode A c₀)
      (mixedSepDetuningOrdinary X.baseData c₀) h₀ r =
      fun y => (mixedDetuningLeadCoeff A c₀ : ℂ) * (1 + mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) y) := by
    funext y
    dsimp only [linearClockUnit]
    simp only [hrc]
    rw [detuning_leading X]
    unfold mixedSepThetaH
    dsimp [h₀, r]
    simp only [add_assoc]
    rfl
  have hlin := linearClockUnit_eval P (mixedDetuningCoeff A c₀) (mixedDetuningNode A c₀)
    (mixedSepDetuningOrdinary X.baseData c₀) h₀ r (isOpen_mixedChartData_ordinaryDomain X.baseData)
    (germ_mem_mixedChartData_ordinaryDomain X.baseData)
    (fun w hw => ((X.baseData.clock 1).analytic w hw.1.2).sub
      (analyticAt_const.mul ((X.baseData.clock 0).analytic w hw.1.1.2)))
    (by rw [detuning_leading X]; exact X.detuning_coeff) (detuning_before X) hInv hRat
  rw [hunit] at hlin
  exact ⟨hlin.1, hlin.2.trans (formal_detuning_linear X).symm⟩

theorem inverseH_eval (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    (X.baseRooms.presentation ν hν).flagEvaluation
      (fun y => y.1 ⟨X.baseRooms.size ν + 1 + m, by dsimp only [MixedSepChargeRooms.presentation]; omega⟩ *
        (1 + mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) y)⁻¹) =
      Ring.inverse (formalDetuning A c₀) := by
  let P := X.baseRooms.presentation ν hν
  have hθ := thetaH_pair X ν hν
  have he : formalDetuning A c₀ * P.flagEvaluation
      (fun y => y.1 ⟨X.baseRooms.size ν + 1 + m, by dsimp [P, MixedSepChargeRooms.presentation]; omega⟩ *
        (1 + mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) y)⁻¹) = 1 := by
    rw [← (clockH_unit X ν hν).2,
      eval_scale P (mixedDetuningLeadCoeff A c₀ : ℂ) hθ.1,
      P.flagEvaluation_mul (sa_coord P _) hθ.2.1]
    calc
      _ = (formalScale D (mixedDetuningNode A c₀) * P.flagEvaluation
          (fun y => y.1 ⟨X.baseRooms.size ν + 1 + m, by dsimp [P, MixedSepChargeRooms.presentation]; omega⟩) *
          flagConstant m (fun _ => (mixedDetuningLeadCoeff A c₀ : ℂ))) *
        (P.flagEvaluation (fun y => 1 + mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) y) *
          P.flagEvaluation (fun y => (1 + mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) y)⁻¹)) := by ring
      _ = 1 := by
        rw [slot_inverseH X ν hν, formal_h₀ _ _ X.detuning_coeff, hθ.2.2, one_mul]
  have hu := IsUnit.of_mul_eq_one _ he
  calc
    _ = Ring.inverse (formalDetuning A c₀) *
      (formalDetuning A c₀ * P.flagEvaluation
        (fun y => y.1 ⟨X.baseRooms.size ν + 1 + m, by dsimp [P, MixedSepChargeRooms.presentation]; omega⟩ *
          (1 + mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) y)⁻¹)) := by
      rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    _ = _ := by rw [he, mul_one]

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
