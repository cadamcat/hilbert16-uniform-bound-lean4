import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
/-! # Power series in one variable with analytic coefficients -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric Filter

/- Proof sketch. The partial sums `Σ_{m<N} t m x * u ^ m` are analytic on `U ×ˢ ball 0 r`
(finite sums of products of analytic functions of `x` and polynomials in `u`). On that set
`‖t m x * u ^ m‖ ≤ M m * r ^ m`, summable, so by the Weierstrass M-test
(`tendstoUniformlyOn_tsum_nat`) the partial sums converge uniformly to the sum. Transport
`E × ℂ` to `Fin n → ℂ` by `(Module.finBasis ℂ (E × ℂ)).equivFunL` and apply
`Hilbert16.OneRateLayers.analyticOnNhd_of_tendstoUniformlyOn`. -/
/-- A power series in `u` whose coefficients are analytic in parameters and bounded by a
sequence summable against `r ^ m` is jointly analytic on `U × ball 0 r`. -/
theorem analyticOnNhd_tsum_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    {t : ℕ → E → ℂ} (ht : ∀ m, AnalyticOnNhd ℂ (t m) U) {M : ℕ → ℝ}
    (hM : ∀ m, ∀ x ∈ U, ‖t m x‖ ≤ M m) (hsum : Summable (fun m => M m * r ^ m)) :
    AnalyticOnNhd ℂ (fun y : E × ℂ => ∑' m, t m y.1 * y.2 ^ m) (U ×ˢ ball 0 r) := by
  let n : ℕ := Module.finrank ℂ (E × ℂ)
  let e : (E × ℂ) ≃L[ℂ] (Fin n → ℂ) :=
    (Module.finBasis ℂ (E × ℂ)).equivFunL
  let V : Set (Fin n → ℂ) := e.symm ⁻¹' (U ×ˢ ball 0 r)
  let term : ℕ → (Fin n → ℂ) → ℂ := fun m z =>
    t m (e.symm z).1 * (e.symm z).2 ^ m
  have hV : IsOpen V := by
    exact (hU.prod Metric.isOpen_ball).preimage e.symm.continuous
  have hterm : ∀ m, AnalyticOnNhd ℂ (term m) V := by
    intro m z hz
    have hz' : e.symm z ∈ U ×ˢ ball 0 r := hz
    rcases hz' with ⟨hx, hu⟩
    have hsnd : AnalyticAt ℂ (fun z : Fin n → ℂ => (e.symm z).2) z :=
      analyticAt_snd.comp (e.symm.analyticAt z)
    have hcoeff : AnalyticAt ℂ (fun z : Fin n → ℂ => t m (e.symm z).1) z := by
      have hcoeff' : AnalyticAt ℂ (fun y : E × ℂ => t m y.1) (e.symm z) :=
        (ht m (e.symm z).1 hx).comp analyticAt_fst
      exact hcoeff'.comp (e.symm.analyticAt z)
    change AnalyticAt ℂ (fun z : Fin n → ℂ =>
      t m (e.symm z).1 * (e.symm z).2 ^ m) z
    exact hcoeff.mul (hsnd.pow m)
  have hbound : ∀ m z, z ∈ V → ‖term m z‖ ≤ M m * r ^ m := by
    intro m z hz
    have hz' : e.symm z ∈ U ×ˢ ball 0 r := hz
    rcases hz' with ⟨hx, hu⟩
    have huNorm : ‖(e.symm z).2‖ ≤ r := by
      have hlt : ‖(e.symm z).2‖ < r := by
        simpa only [Metric.mem_ball, dist_zero_right] using hu
      exact le_of_lt hlt
    have hpow : ‖(e.symm z).2‖ ^ m ≤ r ^ m :=
      pow_le_pow_left₀ (norm_nonneg _) huNorm m
    have hMnonneg : 0 ≤ M m := (norm_nonneg _).trans (hM m (e.symm z).1 hx)
    calc
      ‖term m z‖ = ‖t m (e.symm z).1‖ * ‖(e.symm z).2‖ ^ m := by
        simp [term, norm_pow]
      _ ≤ M m * r ^ m :=
        mul_le_mul (hM m (e.symm z).1 hx) hpow
          (pow_nonneg (norm_nonneg _) _) hMnonneg
  have hpartial : ∀ N, AnalyticOnNhd ℂ
      (fun z => ∑ m ∈ Finset.range N, term m z) V := by
    intro N z hz
    apply Finset.analyticAt_fun_sum
    intro m hm
    exact hterm m z hz
  have huniform := tendstoUniformlyOn_tsum_nat hsum hbound
  let limit : (Fin n → ℂ) → ℂ := fun z => ∑' m, term m z
  have hlimit : AnalyticOnNhd ℂ limit V :=
    Hilbert16.OneRateLayers.analyticOnNhd_of_tendstoUniformlyOn hV hpartial huniform
  have hcomp := hlimit.compContinuousLinearMap (u := e.toContinuousLinearMap)
  have hset : e.toContinuousLinearMap ⁻¹' V = U ×ˢ ball 0 r := by
    ext y
    simp [V]
  have hfun : (fun y : E × ℂ => limit (e y)) =
      (fun y => ∑' m, t m y.1 * y.2 ^ m) := by
    funext y
    simp [limit, term]
  rw [hset] at hcomp
  change AnalyticOnNhd ℂ (fun y : E × ℂ => limit (e y)) (U ×ˢ ball 0 r) at hcomp
  rw [hfun] at hcomp
  exact hcomp

end Hilbert16.AdditiveA
