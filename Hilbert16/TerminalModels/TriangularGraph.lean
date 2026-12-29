import Mathlib.Analysis.Calculus.Deriv.Comp
import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
/-! # Regular graphs retaining successive analytic coordinate shifts -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.Graphs Set
open scoped Topology

theorem analyticAt_snoc {n : ℕ} (f : Space n → ℝ) (x : Space n)
    (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y : Space n => (Fin.snoc y (f y) : Space (n + 1))) x := by
  apply AnalyticAt.pi
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [Fin.snoc_last] using hf
  · simpa only [Fin.snoc_castSucc, ContinuousLinearMap.proj_apply] using!
      (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ).analyticAt x

theorem analyticAt_snoc_const {n : ℕ} (x : Space n) (t : ℝ) :
    AnalyticAt ℝ (fun s : ℝ => (Fin.snoc x s : Space (n + 1))) t := by
  apply AnalyticAt.pi
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [Fin.snoc_last, id] using! (analyticAt_id (𝕜 := ℝ) (z := t))
  · simpa only [Fin.snoc_castSucc] using (analyticAt_const (𝕜 := ℝ) (v := x i) (x := t))

end Hilbert16.TerminalModels
