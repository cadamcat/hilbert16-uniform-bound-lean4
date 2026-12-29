import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The real jets of a real function, viewed as complex valued. -/
theorem realJet_ofReal {f : ℝ → ℝ} (hf : ∀ n : ℕ, ContDiff ℝ n f) (r : ℕ) (u : ℝ) :
    realJet r (fun t => (f t : ℂ)) u = ((iteratedDeriv r f u : ℝ) : ℂ) := by
  have hiter : ∀ m : ℕ,
      iteratedDeriv m (fun t : ℝ => (f t : ℂ)) =
        (fun t => (((iteratedDeriv m f : ℝ → ℝ) t : ℝ) : ℂ)) := by
    intro m
    induction m with
    | zero =>
        funext t
        simp
    | succ m ih =>
        rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
        funext t
        exact ((hf (m + 1)).differentiable_iteratedDeriv' m t).hasDerivAt.ofReal_comp.deriv
  change deriv^[r] (fun t : ℝ => (f t : ℂ)) u = _
  rw [← iteratedDeriv_eq_iterate]
  exact congrFun (hiter r) u

theorem realJet_eq_iteratedDeriv (r : ℕ) (f : ℝ → ℂ) : realJet r f = iteratedDeriv r f := by
  unfold realJet
  rw [iteratedDeriv_eq_iterate]

end Hilbert16.PackageProofs.PathEstimates
