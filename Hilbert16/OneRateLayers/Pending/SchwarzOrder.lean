import Mathlib.Analysis.Complex.Schwarz
import Hilbert16.OneRateLayers.NormalResidualDefs
/-!
# Schwarz bound for a zero of high order
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma iterate_dslope_zero {f : ℂ → ℂ} {r : ℝ} {K : ℕ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hK : ∀ i ≤ K, iteratedDeriv i f 0 = 0) (hr : 0 < r) (k : ℕ) (hk : k ≤ K) :
    ((Function.swap dslope 0)^[k] f) 0 = 0 := by
  have han : AnalyticAt ℂ f 0 :=
    hf.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  set p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n ↦ iteratedDeriv n f 0 / n.factorial)
  have hp : HasFPowerSeriesAt f p 0 := han.hasFPowerSeriesAt
  have h_iter := HasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope k hp
  have h_coeff : ((Function.swap dslope 0)^[k] f) 0 =
      (FormalMultilinearSeries.fslope^[k] p).coeff 0 := by
    rw [← h_iter.coeff_zero 1, FormalMultilinearSeries.coeff]
  rw [h_coeff, FormalMultilinearSeries.coeff_iterate_fslope, zero_add,
    FormalMultilinearSeries.coeff_ofScalars, hK k hk, zero_div]

private lemma norm_iterate_dslope_le {f : ℂ → ℂ} {r M : ℝ} {K : ℕ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖f z‖ ≤ M)
    (hK : ∀ i ≤ K, iteratedDeriv i f 0 = 0) (hr : 0 < r) :
    ∀ n ≤ K + 1,
      (DifferentiableOn ℂ ((Function.swap dslope 0)^[n] f) (Metric.ball 0 r)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, ‖((Function.swap dslope 0)^[n] f) z‖ ≤ M / r ^ n) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨hf, by simpa using hM⟩
  | succ n ih =>
    intro hn_succ
    have hn : n ≤ K := Nat.le_of_lt_add_one hn_succ
    have ⟨hd, hbd⟩ := ih (Nat.le_succ_of_le hn)
    have hnhds : Metric.ball (0 : ℂ) r ∈ nhds 0 :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
    have hd_succ : DifferentiableOn ℂ ((Function.swap dslope 0)^[n + 1] f) (Metric.ball 0 r) := by
      rw [Function.iterate_succ_apply']
      exact (Complex.differentiableOn_dslope hnhds).mpr hd
    refine ⟨hd_succ, fun z hz ↦ ?_⟩
    rw [Function.iterate_succ_apply']
    have h0 : ((Function.swap dslope 0)^[n] f) 0 = 0 :=
      iterate_dslope_zero hf hK hr n hn
    have h_maps : MapsTo ((Function.swap dslope 0)^[n] f) (Metric.ball 0 r)
        (Metric.closedBall (((Function.swap dslope 0)^[n] f) 0) (M / r ^ n)) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm, h0, sub_zero]
      exact hbd w hw
    have h_le := Complex.norm_dslope_le_div_of_mapsTo_ball hd h_maps hz
    exact h_le.trans_eq (by rw [div_div, ← pow_succ])

/-- A bounded holomorphic function on a disk vanishing to order `K + 1` at the center is bounded by the bound times the `(K + 1)`-st power of the normalized radius. -/
theorem norm_le_of_iteratedDeriv_eq_zero {f : ℂ → ℂ} {r M : ℝ} {K : ℕ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖f z‖ ≤ M)
    (hK : ∀ i ≤ K, iteratedDeriv i f 0 = 0) {z : ℂ} (hz : ‖z‖ < r) :
    ‖f z‖ ≤ M * (‖z‖ / r) ^ (K + 1) := by
  have hr : 0 < r := (norm_nonneg z).trans_lt hz
  have hz_mem : z ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball] using hz
  have h_iter_zero : ∀ k < K + 1, ((Function.swap dslope 0)^[k] f) 0 = 0 := by
    intro k hk
    exact iterate_dslope_zero hf hK hr k (Nat.le_of_lt_add_one hk)
  have h_id := pow_sub_smul_iterate_dslope_of_zero (K + 1) h_iter_zero z
  simp only [sub_zero, smul_eq_mul] at h_id
  have ⟨_, hbd⟩ := norm_iterate_dslope_le hf hM hK hr (K + 1) le_rfl
  have hbd_z := hbd z hz_mem
  have h_norm : ‖f z‖ = ‖z‖ ^ (K + 1) * ‖((Function.swap dslope 0)^[K + 1] f) z‖ := by
    rw [← h_id, norm_mul, norm_pow]
  have h_mul : ‖z‖ ^ (K + 1) * ‖((Function.swap dslope 0)^[K + 1] f) z‖ ≤
      ‖z‖ ^ (K + 1) * (M / r ^ (K + 1)) :=
    mul_le_mul_of_nonneg_left hbd_z (by positivity)
  refine (h_norm.trans_le h_mul).trans_eq ?_
  rw [div_pow]
  ring

end Hilbert16.OneRateLayers
