import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.BaseZero
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ClockUnitFunctions
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Coefficient
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.LivePowers
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.LiveZero
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.MonomialPositive
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.MonomialZero
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.SeriesBounds
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.Retest.ArrayAlgebra
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

private abbrev flag_zero := @(existing% Hilbert16.MixedLayers.mlb_flagConstant_zero from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev eval_zero := @(existing% Hilbert16.MixedLayers.mlb_flagEval_zero from Hilbert16.MixedLayers.Pending.MixedLeafBridge)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

set_option maxHeartbeats 800000 in
theorem term_array_at_charge (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (sign : Bool) (p : ℕ)
    (hcharge : ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 0 +
      c₀ * ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 1 = ν) :
    mixedTerm ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).restrict C) A sign p =
      (leafPresentation X ν hν).flagEvaluation
        (summand X.baseData (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀))
          c₀ ν (X.baseRooms.size ν) (X.baseRooms.enc ν) p) := by
  classical
  let R := MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)
  let μ := R.monomial p
  let P := leafPresentation X ν hν
  by_cases hz : R.coefficient p = 0
  · have ht : mixedTermFunction (R.restrict C) A sign p = fun _ => 0 := by
      funext t
      change R.coefficient p _ _ _ = 0
      rw [hz]
      rfl
    have hs : summand X.baseData R c₀ ν (X.baseRooms.size ν) (X.baseRooms.enc ν) p = fun _ => 0 := by
      funext y
      simp [summand, hz]
    change flagConstant m (mixedTermFunction (R.restrict C) A sign p) * mixedMonomialArray A μ =
      P.flagEvaluation (summand X.baseData R c₀ ν (X.baseRooms.size ν) (X.baseRooms.enc ν) p)
    rw [ht, hs, flag_zero, zero_mul, eval_zero]
  · obtain ⟨hc1, hi1⟩ := live_second_powers C word c₀ p hz
    have hslope : μ.slope = c₀ := jet_slope C word c₀ p
    have hcond : μ.rate 0 + c₀ * μ.rate 1 = ν ∧ μ.clockPower 1 = 0 ∧ μ.inversePower 1 = 0 :=
      ⟨hcharge, hc1, hi1⟩
    have hclock : ∃ g : (Fin P.count → ℂ) × ComplexSpace n → ℂ,
        P.SmallAnalytic g ∧ P.flagEvaluation g = mixedMonomialArray A μ ∧
        summand X.baseData R c₀ ν (X.baseRooms.size ν) (X.baseRooms.enc ν) p =
          fun y => coefficientValue X.baseData R p y.2 * g y := by
      by_cases h0 : ν = 0
      · rcases h0 with rfl
        obtain ⟨hr1, hLP, hInv⟩ := live_zero_shape X p hz hcharge
        have hr0 : μ.rate 0 = 0 := by change μ.rate 1 = 0 at hr1; rw [hr1, mul_zero, add_zero] at hcharge; exact hcharge
        have hclk := zero_clockPart X μ hr0 hr1 hc1 hi1 hslope hLP hInv
        refine ⟨mixedSepZeroClockPart X.baseData c₀ (X.baseRooms.size 0) μ, hclk.1, hclk.2, ?_⟩
        funext y
        unfold summand
        erw [if_pos hcond, if_pos rfl]
        rfl
      · obtain ⟨B, hB, hEnc⟩ := X.baseRooms.enc_complete ν p hz hcharge hc1 hi1
        change (X.baseRooms.enc ν
          (B, ((μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower).toNat,
            (-((μ.detuningPower : ℤ) - μ.inverseDetuningPower)).toNat)).isSome at hEnc
        cases hj : X.baseRooms.enc ν
            (B, ((μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower).toNat,
              (-((μ.detuningPower : ℤ) - μ.inverseDetuningPower)).toNat) with
        | none => simp only [hj, Option.isSome_none, Bool.false_eq_true] at hEnc
        | some j =>
          have hclk := positive_clockPart X ν hν h0 μ B j hcharge hB hc1 hi1 hslope hj
          have hRat : ∃ B : ℚ, (B : ℝ) = μ.rate 1 := ⟨B, hB⟩
          have hChoose : hRat.choose = B := by
            exact_mod_cast hRat.choose_spec.trans hB.symm
          refine ⟨mixedSepClockPart X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.enc ν) B μ,
            hclk.1, hclk.2, ?_⟩
          funext y
          unfold summand
          erw [if_pos hcond, if_neg h0, dif_pos hRat, hChoose]
          rfl
    obtain ⟨g, hg, hge, hgs⟩ := hclock
    have hCS : P.SmallAnalytic (fun y => coefficientValue X.baseData R p y.2) := coefficient_small X ν hν p
    have hCF : P.flagEvaluation (fun y => coefficientValue X.baseData R p y.2) =
        flagConstant m (mixedTermFunction (R.restrict C) A sign p) := coefficient_flag X ν hν sign p
    change flagConstant m (mixedTermFunction (R.restrict C) A sign p) * mixedMonomialArray A μ = _
    rw [hgs, P.flagEvaluation_mul hCS hg, hCF, hge]

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
