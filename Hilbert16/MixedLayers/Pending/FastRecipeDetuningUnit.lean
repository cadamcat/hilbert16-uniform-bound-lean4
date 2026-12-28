import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.PrimaryFormalUnit
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.TaylorGerm
/-! # Units for detuning factors introduced by formal derivatives -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

private theorem mixedMonomialShift_slope (μ : MixedMonomial) (j : ℕ) :
    (mixedMonomialShift μ j).slope = μ.slope := by
  unfold mixedMonomialShift
  split <;> rfl

private theorem mixedFastRecipeJet_slope (C : MixedCertificate K S)
    (word : List (Fin a)) (sign : Bool) (p : ℕ) :
    ((mixedRecipeJet C.layout word (mixedFastRecipe C)).monomial sign p).slope = 0 := by
  induction word generalizing p with
  | nil =>
      simp only [mixedRecipeJet, mixedFastRecipe, mixedFastRecipeMonomial]
      split_ifs <;> rfl
  | cons j rest ih =>
      simp only [mixedRecipeJet, mixedRecipeDerivative, mixedMonomialShift_slope]
      exact ih (p / 11)

private theorem mixedFast_flagConstant_zero :
    flagConstant m (b := b) (fun _ => (0 : ℂ)) = 0 := by
  rw [flagConstant, ordinaryGermAt, dif_pos analyticAt_const]
  have hz : (ComplexOrdinaryGerm.ofFun (fun _ : Space n => (0 : ℂ))
      (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => (0 : ℂ)) b) :
      ComplexOrdinaryGerm b) = 0 := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)
  rw [hz, map_zero]

/-- Every detuning inverse in an ambient fast recipe jet is an inverse of the primary second clock.
Source: `08-mixed.tex:1138–1152,1166–1183`. -/
theorem mixedFastRecipe_jet_detuning_unit (C : MixedCertificate K S)
    (A : PrimitiveFlagMap (.mixed S C) D) (word : List (Fin a)) :
    ∀ sign p, ((mixedRecipeJet C.layout word (mixedFastRecipe C)).monomial sign p).inverseDetuningPower ≠ 0 →
      IsUnit (formalDetuning A ((mixedRecipeJet C.layout word (mixedFastRecipe C)).monomial sign p).slope) := by
  have hprimary : (A.clockExpression 1).IsPrimary := A.large_clock_regime.2.1
  have hW : ∃ r, A.clockExpression 1 = .primary r := by
    cases h : A.clockExpression 1 with
    | primary r => exact ⟨r, rfl⟩
    | ordinary value => simp [h, ClockExpression.IsPrimary] at hprimary
  obtain ⟨r, hr⟩ := hW
  intro sign p _
  have hs := mixedFastRecipeJet_slope C word sign p
  rw [hs]
  have hzero : formalDetuning A 0 = formalClock D (A.clockExpression 1) := by
    simp [formalDetuning, mixedFast_flagConstant_zero]
  rw [hzero, hr]
  simpa [hr] using (primary_formalClock_unit A 1 hr).1

end Hilbert16.MixedLayers
