import Mathlib.Analysis.Complex.Schwarz
/-! # Schwarz bound for a function vanishing to a given order -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open scoped Topology

/- Proof sketch. `f` is analytic at `0` with vanishing derivatives below `J`, so
`f = h ^ J * φ` near `0` with `φ` analytic on the ball (`AnalyticAt` power series, or
`analyticOrderAt` / `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`; away from `0` take
`φ = f / h ^ J`, which is differentiable there and extends across `0`). By the maximum modulus
principle on circles of radius `s → ρ` (`Complex.norm_le_of_forall_mem_frontier_norm_le` on
`closedBall 0 s`), `‖φ‖ ≤ M / s ^ J`, hence `‖φ‖ ≤ M / ρ ^ J` on `closedBall 0 ρ` (let `s ↑ ρ`
or use `s = ρ` directly since `f` is continuous on the closed ball). Then
`‖f h₀‖ = ‖h₀‖ ^ J ‖φ h₀‖ ≤ M (‖h₀‖ / ρ) ^ J`. -/
/-- A function analytic on a neighborhood of the closed disk of radius `ρ`,
bounded by `M` there and vanishing to order `J` at the center, is at most
`M (|h| / ρ) ^ J`. -/
theorem norm_le_of_iteratedDeriv_zero {f : ℂ → ℂ} {ρ ρ' M : ℝ} {J : ℕ} (hρ : 0 < ρ)
    (hρρ' : ρ < ρ') (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ'))
    (hJ : ∀ k < J, iteratedDeriv k f 0 = 0) (hM : ∀ h ∈ Metric.closedBall (0 : ℂ) ρ, ‖f h‖ ≤ M)
    {h₀ : ℂ} (hh₀ : ‖h₀‖ ≤ ρ) : ‖f h₀‖ ≤ M * (‖h₀‖ / ρ) ^ J := by
  have hhball : h₀ ∈ Metric.closedBall (0 : ℂ) ρ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hh₀
  by_cases hJ0 : J = 0
  · subst J
    simpa using hM h₀ hhball
  have hJpos : 0 < J := Nat.pos_of_ne_zero hJ0
  have hρ' : 0 < ρ' := lt_trans hρ hρρ'
  have hzero : f 0 = 0 := by
    simpa using hJ 0 hJpos
  by_cases hlt : ‖h₀‖ < ρ
  · have ha : AnalyticAt ℂ f 0 := hf.analyticAt (Metric.ball_mem_nhds _ hρ')
    let p := FormalMultilinearSeries.ofScalars ℂ
      (fun n => iteratedDeriv n f 0 / n.factorial)
    have hp : HasFPowerSeriesAt f p 0 := by
      simpa [p] using ha.hasFPowerSeriesAt
    have hpartial : p.partialSum J = 0 := by
      funext z
      simp only [FormalMultilinearSeries.partialSum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      simp [p, hJ i hi]
    have hbig : (fun z : ℂ => f z) =O[𝓝 0] (fun z => ‖z‖ ^ J) := by
      have hrem := hp.isBigO_sub_partialSum_pow J
      have heq : (fun z : ℂ => f z) =ᶠ[𝓝 0]
          (fun z => f (0 + z) - p.partialSum J z) := by
        filter_upwards with z
        simp [hpartial]
      exact heq.trans_isBigO hrem
    have hpower : (fun z : ℂ => ‖z‖ ^ J) =o[𝓝 0]
        (fun z => ‖z - 0‖ ^ (J - 1)) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hc] with z hz
      have hz' : ‖z‖ < c := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hpow : J - 1 + 1 = J := Nat.sub_add_cancel hJpos
      have hpow' : ‖z‖ ^ J = ‖z‖ * ‖z‖ ^ (J - 1) := by
        calc
          ‖z‖ ^ J = ‖z‖ ^ (J - 1 + 1) := congrArg (fun n : ℕ => ‖z‖ ^ n) hpow.symm
          _ = ‖z‖ ^ (J - 1) * ‖z‖ := by rw [pow_succ]
          _ = ‖z‖ * ‖z‖ ^ (J - 1) := by ring
      have hbound := mul_le_mul_of_nonneg_right hz'.le
        (pow_nonneg (norm_nonneg z) (J - 1))
      calc
        ‖(‖z‖ ^ J : ℝ)‖ = ‖z‖ * ‖z‖ ^ (J - 1) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg z) J)]
          exact hpow'
        _ ≤ c * ‖z‖ ^ (J - 1) := hbound
        _ = c * ‖(‖z - 0‖ ^ (J - 1) : ℝ)‖ := by
          simp
    have hsmall : (fun z => f z - f 0) =o[𝓝 (0 : ℂ)] (fun z => ‖z - 0‖ ^ (J - 1)) := by
      have heq : (fun z : ℂ => f z - f 0) =ᶠ[𝓝 0] fun z => f z := by
        filter_upwards with z
        simp [hzero]
      exact heq.trans_isLittleO (hbig.trans_isLittleO hpower)
    have hMaps : MapsTo f (Metric.ball (0 : ℂ) ρ) (Metric.closedBall (f 0) M) := by
      intro z hz
      have hz' : z ∈ Metric.closedBall (0 : ℂ) ρ := Metric.ball_subset_closedBall hz
      simpa [hzero, dist_eq_norm] using hM z hz'
    have hineq := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
      (f := f) (c := (0 : ℂ)) (z := h₀) (R₁ := ρ) (R₂ := M) (n := J - 1)
      (hf.mono (Metric.ball_subset_ball hρρ'.le)) hMaps hsmall
      (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
    have hpow : J - 1 + 1 = J := Nat.sub_add_cancel hJpos
    simpa [hzero, dist_eq_norm, hpow] using hineq
  · have heq : ‖h₀‖ = ρ := le_antisymm hh₀ (le_of_not_gt hlt)
    calc
      ‖f h₀‖ ≤ M := hM h₀ hhball
      _ = M * (‖h₀‖ / ρ) ^ J := by simp [heq, hρ.ne']

end Hilbert16.AdditiveA
