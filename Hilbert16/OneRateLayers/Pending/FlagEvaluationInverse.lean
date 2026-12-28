import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.OneRateLayers.Pending.FlagEvaluationOrdinary
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The flag evaluation of a reciprocal -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

namespace FlagPresentation

/-- Ordinary coefficient germs at the base point only depend on the germ of the function. -/
private theorem inverse_ordinaryGermAt_congr {g₁ g₂ : Space n → ℂ} (h : g₁ =ᶠ[nhds b] g₂) :
    ordinaryGermAt b g₁ = ordinaryGermAt b g₂ := by
  unfold ordinaryGermAt
  by_cases h₁ : AnalyticAt ℝ g₁ b
  · have h₂ : AnalyticAt ℝ g₂ b := h₁.congr h
    rw [dite_eq_left h₁, dite_eq_left h₂]
    exact (ComplexOrdinaryGerm.ofFun_eq_iff h₁ h₂).2 h
  · have h₂ : ¬AnalyticAt ℝ g₂ b := fun h₂ => h₁ (h₂.congr h.symm)
    rw [dite_eq_right h₁, dite_eq_right h₂]

/-- The coefficient germ of a function of the small arguments only sees the function on a
neighbourhood of the zero slice over the base point. -/
private theorem inverse_smallCoeffGerm_congr (P : FlagPresentation E)
    {F₁ F₂ : (Fin P.count → ℂ) × ComplexSpace n → ℂ} {ρ : ℝ} {V : Set (ComplexSpace n)}
    (hρ : 0 < ρ) (hV : IsOpen V) (hb : complexify b ∈ V)
    (hF : ∀ y ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V, F₁ y = F₂ y) (β : Fin P.count → ℕ) :
    P.smallCoeffGerm F₁ β = P.smallCoeffGerm F₂ β := by
  unfold smallCoeffGerm
  apply inverse_ordinaryGermAt_congr
  have hcont : Continuous (complexify : Space n → ComplexSpace n) := by
    unfold complexify
    fun_prop
  have hev : ∀ᶠ t in nhds b, complexify t ∈ V :=
    hcont.continuousAt.eventually_mem (hV.mem_nhds hb)
  have hU : IsOpen (Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V) :=
    Metric.isOpen_ball.prod hV
  filter_upwards [hev] with t ht
  have hmem : ((0 : Fin P.count → ℂ), complexify t) ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V :=
    Set.mk_mem_prod (Metric.mem_ball_self hρ) ht
  have heq : F₁ =ᶠ[nhds ((0 : Fin P.count → ℂ), complexify t)] F₂ :=
    Filter.eventually_of_mem (hU.mem_nhds hmem) hF
  unfold smallTaylorCoeff
  rw [(heq.iteratedFDeriv ℂ (multiIndexList β).length).eq_of_nhds]

/-- The flag evaluation only sees the function on a neighbourhood of the zero slice over the
base point. -/
private theorem inverse_flagEvaluation_congr (P : FlagPresentation E)
    {F₁ F₂ : (Fin P.count → ℂ) × ComplexSpace n → ℂ} {ρ : ℝ} {V : Set (ComplexSpace n)}
    (hρ : 0 < ρ) (hV : IsOpen V) (hb : complexify b ∈ V)
    (hF : ∀ y ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V, F₁ y = F₂ y) :
    P.flagEvaluation F₁ = P.flagEvaluation F₂ := by
  unfold flagEvaluation
  congr 1
  funext ν
  refine finsum_congr fun β => ?_
  rw [inverse_smallCoeffGerm_congr P hρ hV hb hF β]

/-- The flag evaluation of the constant function one is the unit. -/
private theorem inverse_flagEvaluation_one (P : FlagPresentation E) :
    P.flagEvaluation (fun _ => (1 : ℂ)) = 1 := by
  have hone : P.flagEvaluation (fun _ => (1 : ℂ)) =
      flagConstant m (fun _ : Space n => (1 : ℂ)) :=
    P.flagEvaluation_ordinary (h := fun _ => (1 : ℂ)) (V := Set.univ) isOpen_univ
      (Set.mem_univ _) analyticOnNhd_const
  have h₁ : AnalyticAt ℝ (fun _ : Space n => (1 : ℂ)) b := analyticAt_const
  have hg : ordinaryGermAt b (fun _ : Space n => (1 : ℂ)) = 1 := by
    unfold ordinaryGermAt
    rw [dite_eq_left h₁]
    rfl
  rw [hone]
  unfold flagConstant
  rw [hg, map_one]

/- Proof sketch. `f · g = 1` near the zero slice (`hfg`) and `flagEvaluation_mul` give
`flagEvaluation f * flagEvaluation g = flagEvaluation 1 = 1` (`flagEvaluation_ordinary` with `h = 1`), so
`flagEvaluation g` is the ring inverse of the unit `flagEvaluation f` (`Ring.inverse_eq_of_mul_eq_one`-type,
`IsUnit.of_mul_eq_one`). -/
/-- The flag evaluation of a reciprocal is the ring inverse. -/
theorem flagEvaluation_inverse (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g)
    (hfg : ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
      ∀ y ∈ Metric.ball 0 ρ ×ˢ V, f y * g y = 1) :
    P.flagEvaluation g = Ring.inverse (P.flagEvaluation f) := by
  obtain ⟨ρ, V, hρ, hV, hb, hfg'⟩ := hfg
  have hcongr : P.flagEvaluation (fun y => f y * g y) = P.flagEvaluation (fun _ => (1 : ℂ)) :=
    inverse_flagEvaluation_congr P hρ hV hb hfg'
  have hprod : P.flagEvaluation f * P.flagEvaluation g = 1 := by
    rw [← P.flagEvaluation_mul hf hg, hcongr, inverse_flagEvaluation_one P]
  have hunit : IsUnit (P.flagEvaluation f) := IsUnit.of_mul_eq_one _ hprod
  calc P.flagEvaluation g
      = Ring.inverse (P.flagEvaluation f) * P.flagEvaluation f * P.flagEvaluation g := by
        rw [Ring.inverse_mul_cancel _ hunit, one_mul]
    _ = Ring.inverse (P.flagEvaluation f) * (P.flagEvaluation f * P.flagEvaluation g) := by
        rw [mul_assoc]
    _ = Ring.inverse (P.flagEvaluation f) := by
        rw [hprod, mul_one]

end FlagPresentation

end Hilbert16.OneRateLayers
