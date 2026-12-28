import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-! # One-variable power series with a summable majorant -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric

/- Proof sketch. Let `p := FormalMultilinearSeries.ofScalars ℂ t`; its radius is at least `r`
(`le_radius_of_summable_norm` with `‖p m‖ = ‖t m‖`), so `p.hasFPowerSeriesOnBall` on
`ball 0 r` with sum `u ↦ Σ' t m u ^ m` (`ofScalars_apply_eq`, `p.hasSum`). The coefficients at
the center follow from `HasFPowerSeriesOnBall.factorial_smul`. For the derivative, apply
`HasFPowerSeriesOnBall.fderiv`, compose with evaluation at `1`, and compute the resulting
coefficients using `factorial_smul` and `iteratedDeriv_succ'`. -/
/-- A power series whose coefficients are summable against `r ^ m` converges on the open
disk of radius `r`, has the coefficients as Taylor coefficients at the center, and is
differentiated termwise there. -/
theorem power_series_facts {t : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ht : Summable (fun m => ‖t m‖ * r ^ m)) :
    (∀ u ∈ ball (0 : ℂ) r, HasSum (fun m => t m * u ^ m) (∑' m, t m * u ^ m)) ∧
      (∀ m, iteratedDeriv m (fun u => ∑' j, t j * u ^ j) 0 / (m.factorial : ℂ) = t m) ∧
      ∀ u ∈ ball (0 : ℂ) r, HasDerivAt (fun u => ∑' j, t j * u ^ j)
        (∑' m, ((m + 1 : ℕ) : ℂ) * t (m + 1) * u ^ m) u ∧
        HasSum (fun m => ((m + 1 : ℕ) : ℂ) * t (m + 1) * u ^ m)
          (∑' m, ((m + 1 : ℕ) : ℂ) * t (m + 1) * u ^ m) := by
  let rnn : NNReal := ⟨r, hr.le⟩
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ t
  let f : ℂ → ℂ := fun u => ∑' m, t m * u ^ m
  let q : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) * t (n + 1)
  let ev : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)
  let R : FormalMultilinearSeries ℂ ℂ ℂ := ev.compFormalMultilinearSeries p.derivSeries
  have hrad : (rnn : ENNReal) ≤ p.radius := by
    apply FormalMultilinearSeries.le_radius_of_summable_norm p
    have hval : (rnn : ℝ) = r := rfl
    simpa [p, FormalMultilinearSeries.ofScalars_norm, hval] using ht
  have hradpos : 0 < p.radius := (ENNReal.coe_pos.mpr (show 0 < rnn by exact hr)).trans_le hrad
  have hfsum : f = p.sum := by
    funext u
    simp [f, p, FormalMultilinearSeries.sum, mul_comm]
  have hpower : HasFPowerSeriesOnBall f p 0 (rnn : ENNReal) := by
    rw [hfsum]
    exact (p.hasFPowerSeriesOnBall hradpos).mono
      (ENNReal.coe_pos.mpr (show 0 < rnn by exact hr)) hrad
  have hcoeff (m : ℕ) : iteratedDeriv m f 0 = (m.factorial : ℂ) * t m := by
    simpa [p, f, FormalMultilinearSeries.ofScalars_apply_eq,
      iteratedDeriv_eq_iteratedFDeriv] using (hpower.factorial_smul (1 : ℂ) m).symm
  have hderivPower : HasFPowerSeriesOnBall (deriv f) R 0 (rnn : ENNReal) := by
    have h := ev.comp_hasFPowerSeriesOnBall hpower.fderiv
    have heval : (fun u : ℂ => ev (fderiv ℂ f u)) = deriv f := by
      funext u
      rw [← toSpanSingleton_deriv]
      simp [ev]
    convert h using 1
    · exact heval.symm
  have hRcoeff (n : ℕ) : R n (fun _ : Fin n => (1 : ℂ)) = q n := by
    have hfact := hderivPower.factorial_smul (1 : ℂ) n
    have hfact' : (n.factorial : ℂ) • R n (fun _ : Fin n => (1 : ℂ)) =
        iteratedDeriv n (deriv f) 0 := by
      simpa only [← Nat.cast_smul_eq_nsmul ℂ, iteratedDeriv_eq_iteratedFDeriv] using hfact
    rw [← iteratedDeriv_succ', hcoeff (n + 1)] at hfact'
    have hmul : (n.factorial : ℂ) * R n (fun _ : Fin n => (1 : ℂ)) =
        (n.factorial : ℂ) * q n := by
      calc
        (n.factorial : ℂ) * R n (fun _ : Fin n => (1 : ℂ)) =
            ((n + 1).factorial : ℂ) * t (n + 1) := by
          simpa [smul_eq_mul] using hfact'
        _ = (n.factorial : ℂ) * q n := by
          simp only [q, Nat.factorial_succ, Nat.cast_mul]
          ring
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero) hmul
  have hRterm (n : ℕ) (u : ℂ) : R n (fun _ : Fin n => u) = q n * u ^ n := by
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
    change (∏ i : Fin n, u) • R n (fun _ : Fin n => (1 : ℂ)) = q n * u ^ n
    rw [hRcoeff n]
    simp [smul_eq_mul, Finset.prod_const, Fintype.card_fin, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    have hu' : u ∈ Metric.eball (0 : ℂ) (rnn : ENNReal) := by
      rw [Metric.eball_coe]
      change u ∈ ball (0 : ℂ) r
      exact hu
    simpa [f, p, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hpower.hasSum hu'
  · intro m
    rw [hcoeff m]
    field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero]
  · intro u hu
    have hu' : u ∈ Metric.eball (0 : ℂ) (rnn : ENNReal) := by
      rw [Metric.eball_coe]
      change u ∈ ball (0 : ℂ) r
      exact hu
    have hseries : HasSum (fun n => q n * u ^ n) (deriv f u) := by
      simpa only [zero_add, hRterm] using hderivPower.hasSum hu'
    have hderivAt : HasDerivAt f (deriv f u) u :=
      (hpower.analyticAt_of_mem hu').hasStrictDerivAt.hasDerivAt
    have hderivAt' : HasDerivAt f (∑' n, q n * u ^ n) u := by
      rw [hseries.tsum_eq]
      exact hderivAt
    have hsumTarget : HasSum (fun n => q n * u ^ n) (∑' n, q n * u ^ n) := by
      rw [hseries.tsum_eq]
      exact hseries
    exact ⟨by simpa [f, q] using hderivAt', by simpa [q] using hsumTarget⟩

end Hilbert16.AdditiveA
