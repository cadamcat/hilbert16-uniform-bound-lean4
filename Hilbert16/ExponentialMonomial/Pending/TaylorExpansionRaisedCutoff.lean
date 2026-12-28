import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TaylorAdjustedCutoffBudget
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowProduct
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientProductCongruence
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientProductValues
import Hilbert16.ExponentialMonomial.Pending.TaylorMinExponentLowerBound
import Hilbert16.ExponentialMonomial.Pending.TaylorPositiveExpansionCoefficients
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

/- Source: 04-calculus.tex:292–303,315–346.
Let e be the extracted rate, S the actual finite factor product, L=min0
(minExponent S), and P=M-e-L. adjustedCutoff_le_coreBudget gives P<=T.
For the SAME coreChildren(T), raise positiveExpansion's cutoff from P to T;
its coefficient agreement holds below P. S has lower bound L by
minExponent_lowerBound, and the positive series has lower bound0. Apply
CoefficientsEqBelow.mul to preserve the product below P+L=M-e, then the
fixed degree-zero base term. Remove the outer truncate and shift using c<M.
No equality between minima for different child cutoffs is asserted.
-/
/-- expandTerm coefficient eq raised.
Source: 04-calculus.tex:292–303,315–346. -/
private theorem coefficientValue_baseMul (v : TermValuation m (d + 1))
    (τ : TaylorTerm m d) (x : TaylorSeries m (d + 1)) (c : ℝ) :
    TaylorSeries.coefficientValue v c
        (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)] x) =
      TaylorTerm.value v (BandExpansion.baseTerm τ) *
        TaylorSeries.coefficientValue v c x := by
  rw [TaylorSeries.coefficientValue, TaylorSeries.coeffAt_value_mul]
  simp [TaylorSeries.coefficientValue]

theorem BandExpansion.expandTerm_coefficient_eq_raised
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m)
    (τ : TaylorTerm m d) (M T c : ℝ)
    (hT : M + coreKidShift C sign d hd τ ≤ T) (hc : c < M)
    (v : TermValuation m (d + 1)) :
    TaylorSeries.coefficientValue v c
        (BandExpansion.expandTerm F (coreChildren C sign d hd T) hd M τ) =
      TaylorSeries.coefficientValue v (c - τ.rate ⟨d, hd⟩)
        (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
          (TaylorSeries.mul
            (BandExpansion.factorProduct (coreChildren C sign d hd T) τ)
            (BandExpansion.positiveExpansion F (coreChildren C sign d hd T) T τ))) := by
  let K := coreChildren C sign d hd T
  let e := τ.rate ⟨d, hd⟩
  let factors := τ.factors.foldr
    (fun f acc => TaylorSeries.mul (BandExpansion.factorSeries K f.1 f.2) acc)
    TaylorSeries.one
  let L := min 0 (TaylorSeries.minExponent factors)
  let P := M - e - L
  have hbudget : P ≤ M + coreKidShift C sign d hd τ := by
    dsimp [P, L, e, factors]
    simpa [BandExpansion.factorProduct] using
      (BandExpansion.adjustedCutoff_le_coreBudget C sign hd M T τ)
  have hPT : P ≤ T := le_trans hbudget hT
  have hshape :
      BandExpansion.expandTerm F K hd M τ =
        TaylorSeries.truncate M (TaylorSeries.shift e
          (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
            (TaylorSeries.mul factors
              (BandExpansion.positiveExpansion F K P τ)))) := by
    dsimp [BandExpansion.expandTerm, K, e, factors, P, L,
      BandExpansion.factorProduct, BandExpansion.positiveExpansion]
  have hfactor : TaylorSeries.LowerBound L factors := by
    have hmin := TaylorSeries.minExponent_lowerBound factors
    exact TaylorSeries.LowerBound.mono (by dsimp [L]; exact min_le_right _ _) hmin
  have hpositive (Q : ℝ) :
      TaylorSeries.LowerBound 0 (BandExpansion.positiveExpansion F K Q τ) := by
    unfold BandExpansion.positiveExpansion
    have hrate : TaylorSeries.LowerBound 0
        (TaylorSeries.expTrunc Q ((List.finRange m).flatMap fun l =>
          if d < l.val then
            TaylorSeries.smul (-(τ.rate l : ℂ)) (BandExpansion.rateDifference F K Q l)
          else [])) := by
      apply TaylorSeries.lowerBound_expTrunc
      apply TaylorSeries.lowerBound_flatMap
      intro l hl
      by_cases h : d < l.val
      · simpa [h] using TaylorSeries.lowerBound_smul _
          (BandExpansion.rateDifference_lowerBound F K Q l)
      · simp [h, TaylorSeries.lowerBound_nil]
    simpa only [zero_add] using
      (TaylorSeries.lowerBound_mulTrunc
        (BandExpansion.backgrounds_lowerBound K Q τ (List.finRange m)) hrate)
  have hposP := hpositive P
  have hposT := hpositive T
  have hstable :
      TaylorSeries.CoefficientsEqBelow v P
        (BandExpansion.positiveExpansion F K P τ)
        (BandExpansion.positiveExpansion F K T τ) := by
    simpa [min_eq_left hPT] using
      (BandExpansion.positiveExpansion_coefficients_stable
        (C := C) (sign := sign) (hd := hd) (T1 := T) (T2 := T)
        (M1 := P) (M2 := T) hPT le_rfl τ v)
  have hproduct :
      TaylorSeries.CoefficientsEqBelow v (P + L)
        (TaylorSeries.mul factors (BandExpansion.positiveExpansion F K P τ))
        (TaylorSeries.mul factors (BandExpansion.positiveExpansion F K T τ)) := by
    refine TaylorSeries.CoefficientsEqBelow.mul v (P + L) L 0 factors factors
      (BandExpansion.positiveExpansion F K P τ)
      (BandExpansion.positiveExpansion F K T τ) hfactor hfactor hposP hposT ?_ ?_
    · intro q hq
      rfl
    · intro q hq
      apply hstable q
      have : q < (P + L) - L := hq
      linarith
  have hcut : P + L = M - e := by
    dsimp [P]
    ring
  have hinner :
      TaylorSeries.CoefficientsEqBelow v (M - e)
        (TaylorSeries.mul factors (BandExpansion.positiveExpansion F K P τ))
        (TaylorSeries.mul factors (BandExpansion.positiveExpansion F K T τ)) := by
    intro q hq
    apply hproduct q
    rw [hcut]
    exact hq
  calc
    TaylorSeries.coefficientValue v c
        (BandExpansion.expandTerm F K hd M τ) =
      TaylorSeries.coefficientValue v (c - e)
        (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
          (TaylorSeries.mul factors (BandExpansion.positiveExpansion F K P τ))) := by
            simp only [hshape, TaylorSeries.coefficientValue,
              TaylorSeries.coeffAt_truncate hc, TaylorSeries.coeffAt_shift]
    _ = TaylorTerm.value v (BandExpansion.baseTerm τ) *
        TaylorSeries.coefficientValue v (c - e)
          (TaylorSeries.mul factors (BandExpansion.positiveExpansion F K P τ)) :=
      coefficientValue_baseMul v τ _ _
    _ = TaylorTerm.value v (BandExpansion.baseTerm τ) *
        TaylorSeries.coefficientValue v (c - e)
          (TaylorSeries.mul factors (BandExpansion.positiveExpansion F K T τ)) := by
      rw [hinner (c - e) (by linarith)]
    _ = TaylorSeries.coefficientValue v (c - e)
        (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
          (TaylorSeries.mul
            (BandExpansion.factorProduct K τ)
            (BandExpansion.positiveExpansion F K T τ))) := by
      symm
      simpa [factors, BandExpansion.factorProduct] using
        (coefficientValue_baseMul v τ
          (TaylorSeries.mul (BandExpansion.factorProduct K τ)
            (BandExpansion.positiveExpansion F K T τ)) (c - e))

end Hilbert16.ExponentialMonomial
