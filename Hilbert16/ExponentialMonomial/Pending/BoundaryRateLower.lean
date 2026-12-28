import Mathlib.Analysis.Calculus.Deriv.Basic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.RealTower
import Hilbert16.FlagPaths.Rules
/-!
# Boundary-node rate floor

Boundary-node real rates dominate the gap exponential term: the
derivative is the tower derivative (nonnegative by
`towerFun_deriv_nonneg`) plus the gap exponential. Follows the
`boundaryRate_pos` proof, ending with the floor instead of strict
positivity.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint
open Hilbert16.FlagPaths
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k}

private theorem levelFun_deriv_nonneg {h : ℝ → ℝ} (hs : Smooth h) {u : ℝ}
    (hh : 0 ≤ deriv h u) (n : ℕ) : 0 ≤ deriv (levelFun n h) u := by
  induction n with
  | zero => simpa [levelFun_zero] using hh
  | succ n ih =>
    have h1 := (hasDerivAt_levelFun hs n u).deriv
    have hpos : 0 < levelFun (n + 1) h u := by
      rw [levelFun_succ]
      exact Real.exp_pos _
    rw [h1]
    exact mul_nonneg (le_of_lt hpos) ih

private theorem towerFun_deriv_nonneg {f : ℝ → ℝ} (hs : Smooth f) {u : ℝ}
    (hf : 0 ≤ deriv f u) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    0 ≤ deriv (towerFun ℓ f) u := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hℓ)
  have h2f : Smooth (fun t => 2 * f t) := hs.const_mul 2
  have hLpos : 0 < levelFun (n.succ) (fun t => 2 * f t) u := by
    rw [levelFun_succ]
    exact Real.exp_pos _
  have hLd : HasDerivAt (fun t => levelFun (n.succ) (fun t => 2 * f t) t)
      (levelFun (n.succ) (fun t => 2 * f t) u * deriv (fun t => levelFun n (fun t => 2 * f t) t) u) u :=
    hasDerivAt_levelFun h2f n u
  have h2d : 0 ≤ deriv (fun t => 2 * f t) u := by
    have hd : DifferentiableAt ℝ f u := ((hs 1).differentiable (by norm_num) u)
    rw [deriv_const_mul 2 hd]
    exact mul_nonneg (by norm_num) hf
  have hLdnn : 0 ≤ deriv (fun t => levelFun (n.succ) (fun t => 2 * f t) t) u := by
    rw [hLd.deriv]
    exact mul_nonneg (le_of_lt hLpos) (levelFun_deriv_nonneg h2f h2d n)
  have hsq : (fun t => levelFun (n.succ) (fun t => 2 * f t) t ^ 2)
      = fun t => levelFun (n.succ) (fun t => 2 * f t) t * levelFun (n.succ) (fun t => 2 * f t) t := by
    funext t
    exact pow_two _
  have hdiff : DifferentiableAt ℝ (fun t => levelFun (n.succ) (fun t => 2 * f t) t) u :=
    hLd.differentiableAt
  rw [towerFun_eq (by omega : 0 < n.succ), hsq, deriv_fun_mul hdiff hdiff]
  exact add_nonneg (mul_nonneg hLdnn (le_of_lt hLpos)) (mul_nonneg (le_of_lt hLpos) hLdnn)

/-- Boundary-node real rates dominate the gap exponential.
Sketch: follow `boundaryRate_pos`: `hℓ` by `chainLength_pos hn`,
`hx₀` by `hr.2.2 i hfree hlt hn`, `Smooth` of the tower part by
`rw [towerFun_eq hℓ]` then `simpa only [pow_two]` using the
`levelFun_smooth` assembly, `hTnn` by `towerFun_deriv_nonneg`,
gap-exponential `HasDerivAt` as in `uncappedRate_pos`, then
`rw [nd_boundary hfree hlt hn]`, `dsimp only`,
`rw [deriv_fun_add hTdiff hexpH.differentiableAt, hexpH.deriv]` and
close by `le_add_of_nonneg_left hTnn _`. -/

theorem boundaryRate_lower {A : FlagSequence F} {B : ℝ} {s : Fin m}
    (r : ℕ) (i : Fin m) (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∉ Set.range F.freeNode) (u : ℝ) (hr : GoodIndex A s r)
    (hDt : Smooth (nd A B s r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))).R)
    (hDt_nn : 0 ≤ deriv (nd A B s r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))).R u) :
    towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt)
      (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt)) *
      Real.exp (u - anchorAt A s r) ≤ deriv (nd A B s r i).R u := by
  have hℓ : 0 < chainLength (F := F) (succNode i hlt) :=
    chainLength_pos hn
  have _hx₀ : 0 < towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt)) :=
    hr.2.2 i hfree hlt hn
  have h2f : Smooth (fun t => 2 * (nd A B s r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))).R t) :=
    hDt.const_mul 2
  have hL : Smooth (levelFun (chainLength (F := F) (succNode i hlt)) (fun t => 2 * (nd A B s r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))).R t)) :=
    levelFun_smooth h2f _
  have hT : Smooth (towerFun (chainLength (F := F) (succNode i hlt)) (nd A B s r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))).R) := by
    rw [towerFun_eq hℓ]
    simpa only [pow_two] using hL.mul hL
  have hTdiff : DifferentiableAt ℝ (towerFun (chainLength (F := F) (succNode i hlt)) (nd A B s r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))).R) u :=
    (hT 1).differentiable (by norm_num) u
  have hTnn : 0 ≤ deriv (towerFun (chainLength (F := F) (succNode i hlt)) (nd A B s r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))).R) u :=
    towerFun_deriv_nonneg hDt hDt_nn hℓ
  have hexpH : HasDerivAt (fun t => expGap (towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt))) (anchorAt A s r) t)
      ((towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt))) * Real.exp (u - anchorAt A s r)) u := by
    have h1 : HasDerivAt (fun t : ℝ => t - anchorAt A s r) 1 u :=
      (hasDerivAt_id u).sub_const (anchorAt A s r)
    simpa only [expGap, mul_one] using ((h1.exp).const_mul (towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt))))
  rw [nd_boundary hfree hlt hn]
  dsimp only
  rw [deriv_fun_add hTdiff hexpH.differentiableAt, hexpH.deriv]
  exact le_add_of_nonneg_left hTnn

end Hilbert16.ExponentialMonomial
