import Mathlib.Analysis.Calculus.Deriv.Basic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
/-!
# Uncapped-node rate floor

Uncapped-node real rates dominate the gap exponential term: the
derivative is the later rate plus the gap exponential, and the later
rate is nonnegative by hypothesis. No positivity input is needed.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint
open Hilbert16.FlagPaths
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k}

/-- Uncapped-node real rates dominate the gap exponential.
Sketch: follow `uncappedRate_pos`: `rw [nd_uncapped hfree hlt hn hc]`,
`dsimp only`, build the gap-exponential `HasDerivAt` from
`(hasDerivAt_id u).sub_const` + `.exp` + `.const_mul` with
`simpa only [expGap, mul_one]`, then
`rw [deriv_fun_add hDn hexpH.differentiableAt, hexpH.deriv]` and close
by `le_add_of_nonneg_left hnext _`. -/
theorem uncappedRate_lower {A : FlagSequence F} {B : ℝ} {s : Fin m}
    (r : ℕ) (i : Fin m) (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ¬ ∃ d c, CapOwner A i d c)
    (u : ℝ)
    (hDn : DifferentiableAt ℝ (nd A B s r (succNode i hlt)).R u)
    (hnext : 0 ≤ deriv (nd A B s r (succNode i hlt)).R u) :
    gapAt A r i (succNode i hlt) * Real.exp (u - anchorAt A s r) ≤
      deriv (nd A B s r i).R u := by
  rw [nd_uncapped hfree hlt hn hc]
  dsimp only
  have hexpH : HasDerivAt
      (fun t => expGap (gapAt A r i (succNode i hlt)) (anchorAt A s r) t)
      ((gapAt A r i (succNode i hlt)) * Real.exp (u - anchorAt A s r)) u := by
    have h1 : HasDerivAt (fun t : ℝ => t - anchorAt A s r) 1 u :=
      (hasDerivAt_id u).sub_const (anchorAt A s r)
    simpa only [expGap, mul_one] using ((h1.exp).const_mul (gapAt A r i (succNode i hlt)))
  rw [deriv_fun_add hDn hexpH.differentiableAt, hexpH.deriv]
  exact le_add_of_nonneg_left hnext

end Hilbert16.ExponentialMonomial
