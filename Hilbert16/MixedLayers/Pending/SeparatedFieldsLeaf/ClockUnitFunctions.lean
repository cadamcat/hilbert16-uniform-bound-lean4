import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.MixedLayers.Pending.MixedSepRooms
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Base
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ClockUnits
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.DetuningUnits
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ExponentialMonomial
import Hilbert16.MixedLayers.Pending.SeparatedFlagFactsAnalyticOnNhdMixedSepFactor
import Hilbert16.MixedLayers.Pending.SeparatedFlagFactsMixedSepExponentPositive
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagEvaluationInverse
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology


private abbrev small_of_open := @(existing% Hilbert16.MixedLayers.mlb_smallAnalytic_of_open from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev prod_nhd := @(existing% Hilbert16.MixedLayers.mlb_prod_nhd from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev inv_pair := @(existing% Hilbert16.MixedLayers.mlb_flag_inv_mul from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev thetaL_at := @(existing% Hilbert16.MixedLayers.sep_analyticAt_thetaL from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev thetaH_at := @(existing% Hilbert16.MixedLayers.sep_analyticAt_thetaH from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev add_ne := @(existing% Hilbert16.MixedLayers.sep_one_add_ne_zero from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev bg_at := @(existing% Hilbert16.MixedLayers.mlb_bg_analytic from Hilbert16.MixedLayers.Pending.MixedLeafBridge)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

/-- The separated presentation with its finite argument count exposed. -/
abbrev leafPresentation (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    FlagPresentation X.baseExtension where
  count := X.baseRooms.size ν + 2 * m + 2
  exponent := mixedSepExponent A c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν)
  exponent_positive := mixedSepExponent_positive A c₀ X.baseRooms.detuning_lead hν
    (X.baseRooms.size ν) (X.baseRooms.dec ν)
  ordinaryDomain := X.baseData.ordinaryDomain
  ordinaryDomain_open := isOpen_mixedChartData_ordinaryDomain X.baseData
  ordinaryDomain_chart := fun _ hw => hw.1.1.1
  factor := mixedSepFactor X.baseData c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν)
  factor_analytic := analyticOnNhd_mixedSepFactor X.baseData c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν)
  room := mixedSepRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν)
  room_open := X.baseRooms.room_open ν
  value := mixedSepChargeValue X.baseData
    (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν (X.baseRooms.size ν) (X.baseRooms.enc ν)
  analytic := X.baseRooms.analytic ν hν

theorem leafPresentation_eq (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    leafPresentation X ν hν = X.baseRooms.presentation ν hν := rfl

abbrev clockUnitL {E : FlagChartExtension D} (Y : MixedChartData A E) (Q : ℕ)
    (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) : ℂ :=
  (mixedLeadCoeff A : ℂ) * (1 + mixedSepThetaL Y Q y)

abbrev clockUnitH {E : FlagChartExtension D} (Y : MixedChartData A E) (c₀ : ℝ) (Q : ℕ)
    (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) : ℂ :=
  (mixedDetuningLeadCoeff A c₀ : ℂ) * (1 + mixedSepThetaH Y c₀ Q y)

abbrev ratioUnit {E : FlagChartExtension D} (Y : MixedChartData A E) (c₀ : ℝ) (Q : ℕ)
    (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) : ℂ :=
  (mixedLeadCoeff A : ℂ) / (mixedDetuningLeadCoeff A c₀ : ℂ) *
    (1 + mixedSepThetaL Y Q y) / (1 + mixedSepThetaH Y c₀ Q y)

theorem unitL_scale (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    formalScale D (mixedLeadNode A) *
      (leafPresentation X ν hν).flagEvaluation (clockUnitL X.baseData (X.baseRooms.size ν)) =
        formalClock D (A.clockExpression 0) := (clockL_unit X ν hν).2

theorem unitH_scale (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    formalScale D (mixedDetuningNode A c₀) *
      (leafPresentation X ν hν).flagEvaluation (clockUnitH X.baseData c₀ (X.baseRooms.size ν)) =
        formalDetuning A c₀ := (clockH_unit X ν hν).2

theorem analytic_inverse {E : FlagChartExtension D} (P : FlagPresentation E)
    {U : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hU : IsOpen U)
    (h₀ : ((0 : Fin P.count → ℂ), complexify b) ∈ U)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hne : ∀ y ∈ U, f y ≠ 0) :
    P.SmallAnalytic f ∧ P.SmallAnalytic (fun y => (f y)⁻¹) ∧
      P.flagEvaluation f * P.flagEvaluation (fun y => (f y)⁻¹) = 1 ∧
      P.flagEvaluation (fun y => (f y)⁻¹) = Ring.inverse (P.flagEvaluation f) := by
  have hs := small_of_open P hU h₀ hf
  have his := small_of_open P hU h₀ (fun y hy => (hf y hy).inv (hne y hy))
  obtain ⟨ρ, V, hρ, hV, hb, hprod⟩ := prod_nhd hU h₀
  have hfg : ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
      ∀ y ∈ Metric.ball 0 ρ ×ˢ V, f y * (f y)⁻¹ = 1 :=
    ⟨ρ, V, hρ, hV, hb, fun y hy => mul_inv_cancel₀ (hne y (hprod hy))⟩
  exact ⟨hs, his, inv_pair P hs his hfg, P.flagEvaluation_inverse hs his hfg⟩

theorem unitL_data (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    (leafPresentation X ν hν).SmallAnalytic (clockUnitL X.baseData (X.baseRooms.size ν)) ∧
      (leafPresentation X ν hν).SmallAnalytic (fun y => (clockUnitL X.baseData (X.baseRooms.size ν) y)⁻¹) ∧
      (leafPresentation X ν hν).flagEvaluation (clockUnitL X.baseData (X.baseRooms.size ν)) *
        (leafPresentation X ν hν).flagEvaluation (fun y => (clockUnitL X.baseData (X.baseRooms.size ν) y)⁻¹) = 1 ∧
      (leafPresentation X ν hν).flagEvaluation (fun y => (clockUnitL X.baseData (X.baseRooms.size ν) y)⁻¹) =
        Ring.inverse ((leafPresentation X ν hν).flagEvaluation (clockUnitL X.baseData (X.baseRooms.size ν))) := by
  apply analytic_inverse _ (X.baseRooms.room_open ν)
    (zero_mem_room X (X.baseRooms.size ν) (X.baseRooms.radius_pos ν))
  · intro y hy
    exact analyticAt_const.mul (analyticAt_const.add (thetaL_at X.baseData _ y hy.1))
  · intro y hy
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mixedLeadCoeff_pos A).ne')
      (add_ne (hy.2.2.1.trans (by norm_num)))

theorem unitH_data (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    (leafPresentation X ν hν).SmallAnalytic (clockUnitH X.baseData c₀ (X.baseRooms.size ν)) ∧
      (leafPresentation X ν hν).SmallAnalytic (fun y => (clockUnitH X.baseData c₀ (X.baseRooms.size ν) y)⁻¹) ∧
      (leafPresentation X ν hν).flagEvaluation (clockUnitH X.baseData c₀ (X.baseRooms.size ν)) *
        (leafPresentation X ν hν).flagEvaluation (fun y => (clockUnitH X.baseData c₀ (X.baseRooms.size ν) y)⁻¹) = 1 ∧
      (leafPresentation X ν hν).flagEvaluation (fun y => (clockUnitH X.baseData c₀ (X.baseRooms.size ν) y)⁻¹) =
        Ring.inverse ((leafPresentation X ν hν).flagEvaluation (clockUnitH X.baseData c₀ (X.baseRooms.size ν))) := by
  apply analytic_inverse _ (X.baseRooms.room_open ν)
    (zero_mem_room X (X.baseRooms.size ν) (X.baseRooms.radius_pos ν))
  · intro y hy
    exact analyticAt_const.mul (analyticAt_const.add (thetaH_at X.baseData c₀ _ y hy.1))
  · intro y hy
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr X.detuning_coeff)
      (add_ne (hy.2.2.2.1.trans (by norm_num)))

theorem formalScale_isUnit (i : Fin m) : IsUnit (formalScale D i) := by
  rw [formalScale_exponential]
  exact exponentialMonomial_isUnit _ (bg_at i)

theorem formal_clock_units (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    IsUnit (formalClock D (A.clockExpression 0)) ∧ IsUnit (formalDetuning A c₀) := by
  have hL := unitL_data X ν hν
  have hH := unitH_data X ν hν
  constructor
  · rw [← unitL_scale X ν hν]
    exact (formalScale_isUnit _).mul (IsUnit.of_mul_eq_one _ hL.2.2.1)
  · rw [← unitH_scale X ν hν]
    exact (formalScale_isUnit _).mul (IsUnit.of_mul_eq_one _ hH.2.2.1)

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
