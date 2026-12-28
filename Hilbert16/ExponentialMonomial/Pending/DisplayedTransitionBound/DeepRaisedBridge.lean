import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTermSourceDepth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepFactorMinimum
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepIncrementCoefficients
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveCoefficientCongruence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveCoefficients
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowProduct
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientTruncateValue
import Hilbert16.ExponentialMonomial.Pending.TaylorMinExponentLowerBound
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Exact agreement of raised source and deep finite expansions -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The raised source series and the actual deep expansion have equal
values. The comparison uses the deep finite minimum only on the deep side;
no equality of minima or finite child lists is required. -/
theorem raisedSource_value_eq_deepExpansion
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (v : TermValuation m (t.band.val + 1)) (Z : ℂ)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (M : ℝ) (hM : M ≤ max 0 t.budget + 1) :
    let T := M + coreKidShift C t.sign t.band.val t.band.isLt τ
    let K := coreChildren C t.sign t.band.val t.band.isLt T
    TaylorSeries.value v Z (TaylorSeries.truncate M
      (TaylorSeries.shift (τ.rate t.band) (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
        (TaylorSeries.mul (BandExpansion.factorProduct K τ) (BandExpansion.positiveExpansion F K T τ))))) =
    TaylorSeries.value v Z
      (BandExpansion.expandTerm F (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) t.band.isLt M τ) := by
  intro T K
  let Kd := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
  let Pd := BandExpansion.factorProduct Kd τ
  let L := min 0 (TaylorSeries.minExponent Pd)
  let Mp := M - τ.rate t.band - L
  have hmin := deepFactorProduct_minimum_ge C γ scaleCoeff scaleRep h_src A E B t ht τ
  have hMpT : Mp ≤ T := by
    have hl := min_le_right (0 : ℝ) (termLower C t.sign t.band.val t.band.isLt τ)
    dsimp [Mp, T, L, Pd, Kd, coreKidShift, termLower]
    unfold termLower at hl
    linarith
  have hTdeep : T ≤ max 0 t.budget + displayedTransitionDepth C γ t := by
    have hd := displayedTerm_sourceDepth C γ t τ hτ
    dsimp [T]
    linarith
  have hcoeff : TaylorSeries.CoefficientsEqBelow v Mp
      (BandExpansion.positiveExpansion F K T τ) (BandExpansion.positiveExpansion F Kd Mp τ) := by
    apply BandExpansion.positiveExpansion_coefficients_congr F v K Kd Mp T Mp hMpT le_rfl τ
    intro l c hc
    exact backgroundIncrement_core_eq_deep_below C γ scaleCoeff scaleRep h_src A E B t ht v T hTdeep l c
      (lt_of_lt_of_le hc hMpT)
  have hL : TaylorSeries.LowerBound L Pd :=
    TaylorSeries.LowerBound.mono (min_le_right _ _) (TaylorSeries.minExponent_lowerBound Pd)
  have hproduct : TaylorSeries.CoefficientsEqBelow v (M - τ.rate t.band)
      (TaylorSeries.mul Pd (BandExpansion.positiveExpansion F K T τ))
      (TaylorSeries.mul Pd (BandExpansion.positiveExpansion F Kd Mp τ)) := by
    apply TaylorSeries.CoefficientsEqBelow.mul v (M - τ.rate t.band) L 0 _ _ _ _ hL hL
      (BandExpansion.positiveExpansion_nonnegative F K T τ)
      (BandExpansion.positiveExpansion_nonnegative F Kd Mp τ)
    · exact fun _ _ => rfl
    · exact hcoeff
  have hvalue := TaylorSeries.CoefficientsEqBelow.truncate_value v Z (M - τ.rate t.band) _ _ hproduct
  have hshape : BandExpansion.expandTerm F Kd t.band.isLt M τ =
      TaylorSeries.truncate M (TaylorSeries.shift (τ.rate t.band)
        (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
          (TaylorSeries.mul Pd (BandExpansion.positiveExpansion F Kd Mp τ)))) := rfl
  rw [expandTerm_core_eq_deep_factors C γ scaleCoeff scaleRep h_src A E B t ht v Z τ hτ M hM,
    hshape, truncate_shift_baseTerm_value]
  exact congrArg (fun q => TaylorSeries.weight Z (τ.rate t.band) * (BandExpansion.baseTerm τ).value v * q) hvalue

end Hilbert16.ExponentialMonomial
