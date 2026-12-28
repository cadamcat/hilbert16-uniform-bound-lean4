import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Base
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ChargeGrade
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ClockUnitFunctions
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Regime
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Series
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.SeriesBounds
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.TermIdentity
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
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

private abbrev eval_zero := @(existing% Hilbert16.MixedLayers.mlb_flagEval_zero from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev sum_coeff := @(existing% Hilbert16.MixedLayers.mlb_flagSum_coeff from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev germ_zero := @(existing% Hilbert16.MixedLayers.mlb_germ_zero from Hilbert16.MixedLayers.Pending.MixedLeafBridge)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

theorem term_coefficient (X : MixedSeparatedChart G c₀ word A) (sign : Bool) (e : Space m)
    (hν : 0 ≤ mixedLeadCharge A e) (p : ℕ) :
    (mixedTerm ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).restrict C) A sign p).coeff
        (exponentOfCoordinates m e) =
      ((leafPresentation X (mixedLeadCharge A e) hν).flagEvaluation
        (summand X.baseData (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀))
          c₀ (mixedLeadCharge A e) (X.baseRooms.size (mixedLeadCharge A e))
          (X.baseRooms.enc (mixedLeadCharge A e)) p)).coeff (exponentOfCoordinates m e) := by
  let R := MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)
  by_cases hcharge : (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = mixedLeadCharge A e
  · exact congrArg (fun v : FlagArray m n b => v.coeff (exponentOfCoordinates m e))
      (term_array_at_charge X (mixedLeadCharge A e) hν sign p hcharge)
  · have ht := term_coeff_zero_of_charge X (R.restrict C) sign p e hcharge
    have hs : summand X.baseData R c₀ (mixedLeadCharge A e) (X.baseRooms.size (mixedLeadCharge A e))
        (X.baseRooms.enc (mixedLeadCharge A e)) p = fun _ => 0 := by
      funext y
      unfold summand
      rw [if_neg (fun h => hcharge h.1)]
    change (mixedTerm (R.restrict C) A sign p).coeff (exponentOfCoordinates m e) =
      ((leafPresentation X (mixedLeadCharge A e) hν).flagEvaluation
        (summand X.baseData R c₀ (mixedLeadCharge A e) (X.baseRooms.size (mixedLeadCharge A e))
          (X.baseRooms.enc (mixedLeadCharge A e)) p)).coeff (exponentOfCoordinates m e)
    rw [ht, hs, eval_zero]
    simp only [Hilbert16.Retest.CoefficientArray.coeff_zero, Pi.zero_apply]

set_option maxHeartbeats 800000 in
theorem terminal_evaluation (X : MixedSeparatedChart G c₀ word A) (sign : Bool) (e : Space m)
    (hν : 0 ≤ mixedLeadCharge A e) :
    ((mixedTerminalArray
      (fun _ => (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).restrict C) A)
      sign).coeff (exponentOfCoordinates m e) =
      ((leafPresentation X (mixedLeadCharge A e) hν).flagEvaluation
        (leafPresentation X (mixedLeadCharge A e) hν).value).coeff (exponentOfCoordinates m e) := by
  let ν := mixedLeadCharge A e
  let P := leafPresentation X ν hν
  let R := MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)
  let f := summand X.baseData R c₀ ν (X.baseRooms.size ν) (X.baseRooms.enc ν)
  have ht : ∀ p, (mixedTerm (R.restrict C) A sign p).coeff (exponentOfCoordinates m e) =
      (P.flagEvaluation (f p)).coeff (exponentOfCoordinates m e) := term_coefficient X sign e hν
  have hsum := family_summable X sign
  have hfin : {p : ℕ | (P.flagEvaluation (f p)).coeff (exponentOfCoordinates m e) ≠ 0}.Finite := by
    apply (hsum.2 (exponentOfCoordinates m e)).subset
    intro p hp
    change (mixedTerm (R.restrict C) A sign p).coeff (exponentOfCoordinates m e) ≠ 0
    rw [ht p]
    exact hp
  obtain ⟨r, hr, W, hWs, hW0, hdat, hU⟩ := uniform_data X ν hν
  have hE := evaluation_tsum P e f hr hWs hW0 hdat hU hfin
  have hV : P.value = fun y => ∑' p, f p y :=
    value_eq_sum X.baseData R c₀ ν (X.baseRooms.size ν) (X.baseRooms.enc ν)
  change (flagSum (mixedTerm (R.restrict C) A sign)).coeff (exponentOfCoordinates m e) = _
  rw [sum_coeff hsum, finsum_congr ht]
  exact hE.trans (congrArg (fun g => (P.flagEvaluation g).coeff (exponentOfCoordinates m e)) hV.symm)

theorem terminal_coeff (X : MixedSeparatedChart G c₀ word A) (sign : Bool) (e : Space m) :
    ((mixedTerminalArray
      (fun _ => (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).restrict C) A)
      sign).coeff (exponentOfCoordinates m e) =
      ordinaryGermAt b (fun t => if hν : 0 ≤ mixedLeadCharge A e then
        (X.baseRooms.presentation _ hν).extract m le_rfl e (Fin.append (complexify t) (0 : ComplexSpace k)) else 0) := by
  by_cases hν : 0 ≤ mixedLeadCharge A e
  · simp only [dif_pos hν]
    exact (terminal_evaluation X sign e hν).trans (presentation_coeff X _ hν e)
  · rw [terminal_negative X sign e hν]
    simp only [dif_neg hν]
    exact germ_zero.symm

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
