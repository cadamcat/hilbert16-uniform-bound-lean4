import Mathlib.Analysis.Calculus.Deriv.Basic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
/-!
# Capped-node rate floor

For the entire cap `g = y (1 - e^(-x/y))` of the gap exponential
`x = x₀ e^(u-a)` by the cap value `y = τ e^f`, the logarithmic derivative is
`ρ + (1 - ρ) f'` with `ρ = r / (e^r - 1)`, `r = x / y`; since `g ρ = x e^(-r)`,
the cap derivative is at least `x e^(-x/y)` whenever `f' ≥ 0`. The later rate
only adds more.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint
open Hilbert16.FlagPaths
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k}

private theorem capFun_deriv_floor {x₀ a τ : ℝ} {f : ℝ → ℝ}
    (hx : 0 < x₀) (hτ : 0 < τ) (hf : Smooth f) {u : ℝ}
    (hf' : 0 ≤ deriv f u) :
    expGap x₀ a u * Real.exp (-(expGap x₀ a u / (τ * Real.exp (f u)))) ≤
      deriv (capFun x₀ a τ f) u := by
  rw [deriv_capFun hx hτ hf]
  set x : ℝ := expGap x₀ a u
  set y : ℝ := τ * Real.exp (f u)
  set r : ℝ := x / y
  set E : ℝ := Real.exp (-r)
  have hypos : 0 < y := by
    dsimp [y]
    exact capValue_pos hτ u
  have hEpos : 0 < E := by dsimp [E]; exact Real.exp_pos _
  have hEr : E * Real.exp r = 1 := by
    dsimp [E]
    rw [← Real.exp_add]
    simp
  have h1 : 1 + r ≤ Real.exp r := by
    calc
      1 + r = r + 1 := by ring
      _ ≤ Real.exp r := Real.add_one_le_exp r
  have hprod : E * (1 + r) ≤ 1 := by
    calc
      E * (1 + r) ≤ E * Real.exp r := mul_le_mul_of_nonneg_left h1 hEpos.le
      _ = 1 := hEr
  have hfactor : 0 ≤ 1 - (1 + r) * E := by
    have hprod' : (1 + r) * E ≤ 1 := by nlinarith [hprod]
    linarith
  have hry : y * r = x := by
    dsimp [r]
    field_simp
  have hcap : capFun x₀ a τ f u = y * (1 - E) := by
    simp [capFun, x, y, r, E]
  change x * E ≤ deriv f u * capFun x₀ a τ f u + y * E * r * (1 - deriv f u)
  rw [hcap, ← hry]
  calc
    y * r * E ≤ y * r * E + deriv f u * (y * (1 - (1 + r) * E)) := by
      exact le_add_of_nonneg_right (mul_nonneg hf' (mul_nonneg hypos.le hfactor))
    _ = deriv f u * (y * (1 - E)) + y * E * r * (1 - deriv f u) := by ring

/-- Capped-node real rates dominate the gap exponential times `e^(-x/y)`,
where `x` is the gap exponential and `y` the cap value.
Source: 02-flags.tex:309–314 (cap rule), 426–433 (the cap's logarithmic
derivative is positive and bounded below), for the entire cap
`y (1 - e^(-x/y))` calibrated at the anchor gap.
Sketch: `rw [nd_capped hfree hlt hn hc]`, `dsimp only`; `hx₀` by
`capX_pos (hr.2.1 i hlt hn) (capTau_mul_ge hZ)`, `hτ` by `capTau_pos`;
`hcapH := hasDerivAt_capFun hx₀ hτ hDc u`;
`rw [deriv_fun_add hDn hcapH.differentiableAt, deriv_capFun hx₀ hτ hDc]`;
with `x = expGap x₀ a u` (`= x₀ * exp (u - a)`, `unfold expGap`),
`y = τ * exp (f u)`, `r = x / y`, the cap derivative
`f' * y * (1 - e^(-r)) + y * e^(-r) * r * (1 - f')` equals
`x * e^(-r) + f' * y * (1 - (1 + r) * e^(-r))` (`ring_nf` after
`y * r = x` by `field_simp`); the second term is `≥ 0` by `hchild` and
`1 + r ≤ e^r` (`Real.add_one_le_exp`, times `e^(-r)`, `Real.exp_neg`);
close with `le_add_of_nonneg_left hnext`. -/
theorem cappedRate_lower {A : FlagSequence F} {B : ℝ} {s : Fin m}
    (r : ℕ) (i : Fin m) (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ∃ d c, CapOwner A i d c)
    (u : ℝ) (hr : GoodIndex A s r)
    (hDn : DifferentiableAt ℝ (nd A B s r (succNode i hlt)).R u)
    (hDc : Smooth (nd A B s r (F.freeNode (capChild A hc))).R)
    (hnext : 0 ≤ deriv (nd A B s r (succNode i hlt)).R u)
    (hchild : 0 ≤ deriv (nd A B s r (F.freeNode (capChild A hc))).R u) :
    (capX (gapAt A r i (succNode i hlt))
        (capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) *
          A.scale r (F.freeNode (capChild A hc))) * Real.exp (u - anchorAt A s r)) *
      Real.exp (-((capX (gapAt A r i (succNode i hlt))
        (capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) *
          A.scale r (F.freeNode (capChild A hc))) * Real.exp (u - anchorAt A s r)) /
        (capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) *
          Real.exp ((nd A B s r (F.freeNode (capChild A hc))).R u)))) ≤
      deriv (nd A B s r i).R u := by
  rw [nd_capped hfree hlt hn hc]
  dsimp only
  have hZ : 0 < A.scale r (F.freeNode (capChild A hc)) := A.positive _ _
  have hτ : 0 < capTau (gapAt A r i (succNode i hlt))
      (A.scale r (F.freeNode (capChild A hc)))
      ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) :=
    capTau_pos _ _ _
  have hx₀ : 0 < capX (gapAt A r i (succNode i hlt))
      (capTau (gapAt A r i (succNode i hlt))
        (A.scale r (F.freeNode (capChild A hc)))
        ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) *
        A.scale r (F.freeNode (capChild A hc))) :=
    capX_pos (hr.2.1 i hlt hn) (capTau_mul_ge hZ)
  have hcapH := hasDerivAt_capFun (a := anchorAt A s r) hx₀ hτ hDc u
  rw [deriv_fun_add hDn hcapH.differentiableAt]
  simpa only [expGap] using
    (capFun_deriv_floor hx₀ hτ hDc hchild).trans (le_add_of_nonneg_left hnext)

end Hilbert16.ExponentialMonomial
