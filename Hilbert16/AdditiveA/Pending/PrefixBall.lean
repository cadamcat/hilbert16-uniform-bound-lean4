import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixBallInfinite
import Hilbert16.AdditiveA.Pending.PrefixBallOrdinary
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Prefix values on the holomorphic bands on small complex balls
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/- Proof sketch. Case on `G.clockExpression 0` (`additiveWeightedBand`, `PrefixBands.lean`).
`ordinary v`: `hw` is `¬ j ≤ s`, so `additivePrefix_ball_ordinary` with `hjs := Nat.lt_of_not_le`.
`primary r0`, with `l := primaryLead (G.primary r0)`: if `j ≤ l`, the first disjunct of `hw` gives
`¬ j ≤ min l r`, and `additivePrefix_ball_infinite` applies; otherwise `l < j`, and the second and
third disjuncts of `hw` give `s < j` and `σ(l) < j`, so `additivePrefix_ball_formal` applies.
Source: `06-additive.tex:1279–1434`; `07-regular.tex:528–557`. -/
/-- On a band after the outer leading node without bin weights, the prefix value is holomorphic
and bounded by `M exp (c s)` on complex balls of radius `ε₀ exp (-c s) (C₀ W)^{-(m+1)}` about every
point of the prefix domain with ordinary part in the ordinary ball whose scales from node `j` on
are bounded by `W ≥ 1` and have real parts of modulus at most `s`.
Source: `06-additive.tex:1279–1434`; `07-regular.tex:459–509,528–557`. -/
theorem additivePrefix_ball (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hlead : (additiveOuterLeadNode hmodel G).val < j)
    (hw : ¬ additiveWeightedBand hmodel G j) :
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ W) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (additiveChartExtension G) x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ (additivePrefixValue hmodel X G word sign j hj α)
          (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖additivePrefixValue hmodel X G word sign j hj α x‖ ≤ M * Real.exp (c * s) := by
  cases hc : G.clockExpression 0 with
  | ordinary v =>
    -- Ordinary outer leading clock: the band is `j ≤ s`, so `¬ band` gives `s < j`.
    have hv : G.clockExpression 0 = .ordinary v := hc
    simp only [additiveWeightedBand, hc, not_le] at hw
    exact additivePrefix_ball_ordinary hmodel X G hv word sign j hj α hw
  | primary r0 =>
    -- Primary inner clock: `l` the leading node, `s` the outer first index,
    -- `σ(l)` the first index of the coefficient of the inner leading node.
    simp only [additiveWeightedBand, hc] at hw
    by_cases hjl : j ≤ (primaryLead (G.primary r0)).val
    · have hjmin : ¬ j ≤ min (primaryLead (G.primary r0)).val
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r0)))) := fun h => hw (Or.inl h)
      exact additivePrefix_ball_infinite hmodel X G hc word sign j hj α hjmin hjl
    · have hlj : (primaryLead (G.primary r0)).val < j := not_le.mp hjl
      have hsj : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j := by
        by_contra h
        exact hw (Or.inr (Or.inl ⟨hlj, not_lt.mp h⟩))
      have hslj : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < j := by
        by_contra h
        exact hw (Or.inr (Or.inr ⟨hlj, hsj, not_lt.mp h⟩))
      exact additivePrefix_ball_formal hmodel X G hc word sign j hj α hlj hsj hslj

end Hilbert16.AdditiveA
