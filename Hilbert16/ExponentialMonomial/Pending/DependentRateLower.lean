import Mathlib.Analysis.Calculus.Deriv.Basic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealCalc
/-!
# Strict dependent-node rate lower bound

A dependent node is an affine exponential sum over strictly later
nodes plus a constant background, with leading coefficient positive
and earlier coefficients vanishing (frozen `F.leading`). The existing
`affSum` kit (`hasDerivAt_affSum`, `affSum_deriv_bounds`) therefore
gives a leading-term lower bound for its rate, conditional on later
smallness, rate comparison/nonnegativity and background smallness.
This supplies the uniform rate lower bounds the tail-form
comparable-regime premise needs at wide-window (dependent) nodes.
Source: 02-flags.tex:415–424,467–498.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint
open Hilbert16.FlagPaths
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k}

/-- Dependent-node real rates are bounded below by the leading term
when later scales are relatively small, later rates compare and stay
nonnegative, and the constant background is small.
Sketch: set `j₀ := leadingOf i hfree`, `f j := fun u => if i < j then
(nd A B s r j).R u else 0`, `β := fun _ => A.background r i`; prove
`(nd A B s r i).R = affSum (F.coefficient i) f β` by
`rw [nd_dependent hfree]` then `rfl` after `unfold affSum`
(fallback `funext u; simp [affSum]`); `Smooth (f j)` by `by_cases`
on `i < j` with `if_pos`/`if_neg` then `nd_smooth`-via-
`ContDiff.of_le le_top` or `Smooth.const` (cf. `dependent_agreement`
`simp only [hij, ↓reduceIte]` precedent); build
`AffineHyp` from `leadingChild_leadingOf hfree` (`.2.2.2` for
`before`, `.2.2.1` for `lead_pos`, `.2.1` transitivity to rewrite
the `if`s in `small`/`rate_le`/`rate_nonneg`), `rem_deriv` by
`deriv_const`; conclude by `rw [hfun]` and
`(affSum_deriv_bounds hf hβ hhyp).1`. -/
theorem dependentRate_lower {A : FlagSequence F} {B : ℝ} {s : Fin m}
    (r : ℕ) (i : Fin m) (hfree : i ∉ Set.range F.freeNode) (u : ℝ)
    (hr : GoodIndex A s r)
    (hsmall : ∀ j : Fin m, leadingOf i hfree < j →
      Real.exp ((nd A B s r j).R u) ≤ affRatio (F.coefficient i)
        (leadingOf i hfree) * Real.exp ((nd A B s r (leadingOf i hfree)).R u))
    (hrate_le : ∀ j : Fin m, leadingOf i hfree < j →
      deriv (nd A B s r j).R u ≤ deriv (nd A B s r (leadingOf i hfree)).R u)
    (hrate_nn : ∀ j : Fin m, leadingOf i hfree ≤ j →
      0 ≤ deriv (nd A B s r j).R u)
    (hbg : |A.background r i| ≤ F.coefficient i (leadingOf i hfree) / 8 *
      Real.exp ((nd A B s r (leadingOf i hfree)).R u)) :
    3 / 4 * F.coefficient i (leadingOf i hfree) *
      (Real.exp ((nd A B s r (leadingOf i hfree)).R u) *
        deriv (nd A B s r (leadingOf i hfree)).R u) ≤
      deriv (nd A B s r i).R u := by
  set j₀ := leadingOf i hfree
  have hlc := leadingChild_leadingOf hfree
  set f : Fin m → ℝ → ℝ := fun j u => if i < j then (nd A B s r j).R u else 0
  set β : ℝ → ℝ := fun _ => A.background r i
  have hf_eq : ∀ (j : Fin m) (hij : i < j), f j = (nd A B s r j).R := by
    intro j hij
    funext t
    dsimp [f]
    simp only [hij, ↓reduceIte]
  have hfun : (nd A B s r i).R = affSum (F.coefficient i) f β := by
    rw [nd_dependent hfree]
    rfl
  have hf : ∀ j, Smooth (f j) := by
    intro j
    by_cases hij : i < j
    · rw [hf_eq j hij]
      intro n
      exact (nd_smooth hr j).of_le (by exact_mod_cast le_top)
    · have hzero : f j = fun _ => 0 := by
        funext t
        dsimp [f]
        simp only [hij, ↓reduceIte]
      rw [hzero]
      exact Smooth.const 0
  have hβ : Smooth β := Smooth.const _
  have hderiv_β : deriv β u = 0 := deriv_const u (A.background r i)
  have hhyp : AffineHyp (F.coefficient i) f β j₀ u := {
    before := hlc.2.2.2
    lead_pos := hlc.2.2.1
    small := fun j hj => by
      have hij : i < j := lt_trans hlc.2.1 hj
      rw [hf_eq j hij, hf_eq j₀ hlc.2.1]
      exact hsmall j hj
    rate_le := fun j hj => by
      have hij : i < j := lt_trans hlc.2.1 hj
      rw [hf_eq j hij, hf_eq j₀ hlc.2.1]
      exact hrate_le j hj
    rate_nonneg := fun j hj => by
      have hij : i < j := lt_of_lt_of_le hlc.2.1 hj
      rw [hf_eq j hij]
      exact hrate_nn j hj
    rem_value := by
      dsimp [β]
      rw [hf_eq j₀ hlc.2.1]
      exact hbg
    rem_deriv := by
      rw [hderiv_β, abs_zero, hf_eq j₀ hlc.2.1]
      exact mul_nonneg (by linarith [hlc.2.2.1])
        (mul_nonneg (Real.exp_pos _).le (hrate_nn j₀ le_rfl))
  }
  have hbound := (affSum_deriv_bounds hf hβ hhyp).1
  rw [hf_eq j₀ hlc.2.1] at hbound
  rw [hfun]
  exact hbound

end Hilbert16.ExponentialMonomial
