import Mathlib.Analysis.Calculus.Deriv.Basic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionDefs
/-!
# Dependent-node rate nonnegativity

Dependent nodes are triangular exponential sums over strictly later nodes
plus a constant background. Their real rates stay nonnegative when all
later-node rates are nonnegative and all later coefficients are
nonnegative: each later slot contributes a nonnegative product, other
slots are constant. Strict positivity (via the frozen leading-coefficient
data `F.leading`) is a separate leading-term domination argument.
Source: 02-flags.tex:288–350 (nd defining equations).
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint
open Hilbert16.FlagPaths
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k}

/-- Dependent-node real rates stay nonnegative when all later-node rates
are nonnegative and all later coefficients are nonnegative.
Sketch: rewrite with `nd_dependent`, project with `dsimp only`, drop the
constant background with `deriv_add_const`, split the sum with
`deriv_fun_sum` (per-term differentiability from `nd_smooth` via
`ContDiff.of_le le_top` to `Smooth`, then `ContDiff.differentiable` and
`Differentiable.differentiableAt`, as in `towerFun_deriv_nonneg`), then
`Finset.sum_nonneg` over `j`: for `i < j` the term has `HasDerivAt`
`((hR.hasDerivAt).exp.const_mul _)` so its derivative
`c * (exp * rate)` is `≥ 0` by `mul_nonneg` with `Real.exp_pos.le`;
otherwise the term is constant (`if_neg`) with derivative `0` by
`deriv_const`. -/
theorem dependentRate_nonneg {A : FlagSequence F} {B : ℝ} {s : Fin m}
    (r : ℕ) (i : Fin m) (hfree : i ∉ Set.range F.freeNode) (u : ℝ)
    (hr : GoodIndex A s r)
    (hcoeff : ∀ j : Fin m, i < j → 0 ≤ F.coefficient i j)
    (hchild : ∀ j : Fin m, i < j → 0 ≤ deriv (nd A B s r j).R u) :
    0 ≤ deriv (nd A B s r i).R u := by
  rw [nd_dependent hfree]
  dsimp only
  rw [deriv_add_const]
  have hterm : ∀ j : Fin m, HasDerivAt
      (fun y => F.coefficient i j * Real.exp (if i < j then (nd A B s r j).R y else 0))
      (if i < j then F.coefficient i j * (Real.exp ((nd A B s r j).R u) * deriv (nd A B s r j).R u) else 0) u := by
    intro j
    by_cases hij : i < j
    · have heq : (fun y => F.coefficient i j * Real.exp (if i < j then (nd A B s r j).R y else 0)) =
          fun y => F.coefficient i j * Real.exp ((nd A B s r j).R y) := by
        simp only [hij, ↓reduceIte]
      rw [heq]
      simp only [hij, ↓reduceIte]
      have hR : DifferentiableAt ℝ (nd A B s r j).R u :=
        (nd_smooth hr j).differentiable (by simp) u
      exact (hR.hasDerivAt.exp).const_mul (F.coefficient i j)
    · have heq : (fun y => F.coefficient i j * Real.exp (if i < j then (nd A B s r j).R y else 0)) =
          fun _ => F.coefficient i j * Real.exp 0 := by
        simp only [hij, ↓reduceIte]
      rw [heq]
      simp only [hij, ↓reduceIte]
      exact hasDerivAt_const u _
  have hsum : HasDerivAt
      (fun y => ∑ j : Fin m, F.coefficient i j * Real.exp (if i < j then (nd A B s r j).R y else 0))
      (∑ j : Fin m, if i < j then F.coefficient i j * (Real.exp ((nd A B s r j).R u) * deriv (nd A B s r j).R u) else 0) u :=
    HasDerivAt.fun_sum fun j _ => hterm j
  rw [hsum.deriv]
  refine Finset.sum_nonneg fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    exact mul_nonneg (hcoeff j hij) (mul_nonneg (Real.exp_pos _).le (hchild j hij))
  · simp only [hij, ↓reduceIte, le_rfl]

end Hilbert16.ExponentialMonomial
