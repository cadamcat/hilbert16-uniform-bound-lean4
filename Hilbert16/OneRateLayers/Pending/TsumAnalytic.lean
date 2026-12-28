import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
/-!
# Uniformly dominated series of holomorphic functions
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter

/- Proof sketch. Transport to `Fin (finrank ℂ E) → ℂ` by a continuous linear equivalence (`ContinuousLinearEquiv.ofFinrankEq` / `FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq`, composition preserves analyticity in both directions: `AnalyticOnNhd.comp` with `ContinuousLinearMap.analyticOnNhd`). The partial sums `∑_{d < N} f d` are analytic, and converge uniformly on `U` to the `tsum` by the Weierstrass M-test (`tendstoUniformlyOn_tsum_nat` with `hu`, `hb`). Conclude with `analyticOnNhd_of_tendstoUniformlyOn` (Pending/UniformLimitAnalytic.lean). -/
/-- A series of holomorphic functions on an open set of a finite-dimensional complex space with a summable uniform bound has a holomorphic sum. -/
theorem analyticOnNhd_tsum_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {f : ℕ → E → ℂ}
    (hf : ∀ d, AnalyticOnNhd ℂ (f d) U) {u : ℕ → ℝ} (hu : Summable u)
    (hb : ∀ d, ∀ x ∈ U, ‖f d x‖ ≤ u d) : AnalyticOnNhd ℂ (fun x => ∑' d, f d x) U := by
  classical
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hf' : ∀ d, AnalyticOnNhd ℂ (fun y => f d (e.symm y)) (e.symm ⁻¹' U) := fun d =>
    (hf d).compContinuousLinearMap
      (u := (e.symm : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] E))
  have hpartial : ∀ N : ℕ,
      AnalyticOnNhd ℂ (fun y => ∑ d ∈ Finset.range N, f d (e.symm y))
        (e.symm ⁻¹' U) := fun N =>
    Finset.analyticOnNhd_fun_sum (Finset.range N) (fun d _ => hf' d)
  have hconv : TendstoUniformlyOn
      (fun (N : ℕ) => fun y => ∑ d ∈ Finset.range N, f d (e.symm y))
      (fun y => ∑' d, f d (e.symm y)) atTop (e.symm ⁻¹' U) :=
    tendstoUniformlyOn_tsum_nat hu (fun d y hy => hb d (e.symm y) hy)
  have hG : AnalyticOnNhd ℂ (fun y => ∑' d, f d (e.symm y)) (e.symm ⁻¹' U) :=
    analyticOnNhd_of_tendstoUniformlyOn hU' hpartial hconv
  intro x hx
  have hxe : e x ∈ e.symm ⁻¹' U := by simpa using hx
  have h := (hG (e x) hxe).compContinuousLinearMap
    (u := (e : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ))) (x := x)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using h

end Hilbert16.OneRateLayers
