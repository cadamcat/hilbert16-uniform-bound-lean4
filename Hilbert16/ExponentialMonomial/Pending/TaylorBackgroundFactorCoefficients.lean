import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowExponential
import Hilbert16.ExponentialMonomial.Pending.TaylorCoreIncrementCoefficients
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

/- Source: 04-calculus.tex:245–277,315–346.
When the background power is zero both results are one. Otherwise use
backgroundIncrement_coeffAt_stable below min(M1,M2), scalar-value linearity,
backgroundIncrement_positive/positive_smul, and expTrunc stability. The child
cutoffs T1,T2 cover their respective positive-series cutoffs, not each other.
-/
/-- backgroundFactor coefficients stable.
Source: 04-calculus.tex:245–277,315–346. -/
theorem BandExpansion.backgroundFactor_coefficients_stable
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m)
    (T1 T2 M1 M2 : ℝ) (hT1 : M1 ≤ T1) (hT2 : M2 ≤ T2)
    (τ : TaylorTerm m d) (l : Fin m) (v : TermValuation m (d + 1)) :
    TaylorSeries.CoefficientsEqBelow v (min M1 M2)
      (BandExpansion.backgroundFactor (coreChildren C sign d hd T1) M1 τ l)
      (BandExpansion.backgroundFactor (coreChildren C sign d hd T2) M2 τ l) := by
  by_cases hzero : τ.background l = 0
  · simp only [BandExpansion.backgroundFactor, if_pos hzero]
    intro c hc
    rfl
  · simp only [BandExpansion.backgroundFactor, if_neg hzero]
    let x1 := TaylorSeries.smul (τ.background l : ℂ)
      (BandExpansion.backgroundIncrement (coreChildren C sign d hd T1) l)
    let x2 := TaylorSeries.smul (τ.background l : ℂ)
      (BandExpansion.backgroundIncrement (coreChildren C sign d hd T2) l)
    have hcoeff : TaylorSeries.CoefficientsEqBelow v (min M1 M2) x1 x2 := by
      intro c hc
      have hc1 : c < T1 := (lt_of_lt_of_le hc (min_le_left M1 M2)).trans_le hT1
      have hc2 : c < T2 := (lt_of_lt_of_le hc (min_le_right M1 M2)).trans_le hT2
      have hinc := BandExpansion.backgroundIncrement_coeffAt_stable
        C sign hd T1 T2 c hc1 hc2 l
      have hmap (x : TaylorSeries m (d + 1)) :
          TaylorSeries.coeffAt c (TaylorSeries.smul (τ.background l : ℂ) x) =
            (TaylorSeries.coeffAt c x).map (TaylorTerm.smul (τ.background l : ℂ)) := by
        unfold TaylorSeries.coeffAt TaylorSeries.smul
        rw [List.filter_map, List.map_map]
        have hpred :
            (fun p : ℝ × TaylorTerm m (d + 1) => decide (p.1 = c)) ∘
              (fun p : ℝ × TaylorTerm m (d + 1) =>
                (p.1, TaylorTerm.smul (τ.background l : ℂ) p.2)) =
            (fun p : ℝ × TaylorTerm m (d + 1) => decide (p.1 = c)) := by
          funext p
          rfl
        rw [hpred]
        rw [List.map_map]
        rfl
      change TaylorSeries.coefficientValue v c x1 =
        TaylorSeries.coefficientValue v c x2
      simpa only [TaylorSeries.coefficientValue, x1, x2, hmap, hinc]
    have hx1 : TaylorSeries.Positive x1 := by
      exact TaylorSeries.positive_smul _
        (BandExpansion.backgroundIncrement_positive (coreChildren C sign d hd T1) l)
    have hx2 : TaylorSeries.Positive x2 := by
      exact TaylorSeries.positive_smul _
        (BandExpansion.backgroundIncrement_positive (coreChildren C sign d hd T2) l)
    exact TaylorSeries.CoefficientsEqBelow.expTrunc v (min M1 M2) M1 M2 x1 x2
      (min_le_left M1 M2) (min_le_right M1 M2) hx1 hx2 hcoeff

end Hilbert16.ExponentialMonomial
