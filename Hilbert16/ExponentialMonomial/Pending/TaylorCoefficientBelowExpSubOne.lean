import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowPower
import Hilbert16.ExponentialMonomial.Pending.TaylorExponentialCoefficientPadding
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

/- Source: 04-calculus.tex:245–277,315–346.
At c<M pad both coefficient sums to the max of their actual Taylor degrees.
Use expSubOne_coefficient_padded separately, then CoefficientsEqBelow.powTrunc
on each equal-index term with Positive.lowerBound. The common range preserves
all factorial factors; its two original degree bounds may differ.
-/
/-- expSubOne.
Source: 04-calculus.tex:245–277,315–346. -/
theorem TaylorSeries.CoefficientsEqBelow.expSubOne
    (v : TermValuation m d) (M M1 M2 : ℝ) (x y : TaylorSeries m d)
    (hM1 : M ≤ M1) (hM2 : M ≤ M2)
    (hx : TaylorSeries.Positive x) (hy : TaylorSeries.Positive y)
    (hxy : TaylorSeries.CoefficientsEqBelow v M x y) :
    TaylorSeries.CoefficientsEqBelow v M
      (TaylorSeries.expSubOne M1 x) (TaylorSeries.expSubOne M2 y) := by
  intro c hc
  let N := max (TaylorSeries.taylorDegree M1 x) (TaylorSeries.taylorDegree M2 y)
  have hN₁ : TaylorSeries.taylorDegree M1 x ≤ N := by
    dsimp [N]
    exact le_max_left _ _
  have hN₂ : TaylorSeries.taylorDegree M2 y ≤ N := by
    dsimp [N]
    exact le_max_right _ _
  have hpad₁ := TaylorSeries.expSubOne_coefficient_padded
    v M1 c x hx (lt_of_lt_of_le hc hM1) N hN₁
  have hpad₂ := TaylorSeries.expSubOne_coefficient_padded
    v M2 c y hy (lt_of_lt_of_le hc hM2) N hN₂
  have hpow (r : ℕ) :
      TaylorSeries.coefficientValue v c (TaylorSeries.powTrunc M1 x (r + 1)) =
        TaylorSeries.coefficientValue v c (TaylorSeries.powTrunc M2 y (r + 1)) := by
    have h := TaylorSeries.CoefficientsEqBelow.powTrunc
      v M M1 M2 x y hM1 hM2 hx.lowerBound hy.lowerBound hxy (r + 1)
    exact h c hc
  rw [hpad₁, hpad₂]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro r hr
  rw [hpow r]

end Hilbert16.ExponentialMonomial
