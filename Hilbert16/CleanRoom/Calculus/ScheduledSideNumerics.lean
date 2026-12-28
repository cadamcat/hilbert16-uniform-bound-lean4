import Hilbert16.CleanRoom.Calculus.ScheduledSideGauge
import Hilbert16.Separation.InnerBarrier
import Hilbert16.Separation.JoinEnvelope
/-! # The power correction is small on the good collar

The speed grows at most as the reference logarithm times a
polylogarithm. The power correction therefore costs a vanishing
fraction of the join cost, uniformly in the speed.
Source: `02-flags.tex:305–322,581–634`, `03-separation.tex:379–433,799–899`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Separation

variable {D C δ : ℝ} {N : ℕ}

set_option maxHeartbeats 1300000 in
theorem sideGaugeSmall (hD : 0 < D) (hc : 0 ≤ C) (tol : 0 < δ) (N : ℕ) :
    ∃ t, ∀ f r : ℝ, t ≤ f → 0 < r → r ≤ D * f * (1 + Real.log f) ^ N →
      let V := Real.exp f / r
      1 ≤ δ * V ∧ Real.exp 1 * Real.exp (f / 9) ≤ δ * V ∧
        ∀ S : ℂ, 0 < S.re → S.re ≤ C * V + 1 → |(Complex.log S).re - f| ≤ 1 →
          (S / Complex.log S).re ≤ 2 * (δ * V) := by
  obtain ⟨x, _, half⟩ := exists_exp_half_le_scaled_exp_div_of_polylog D δ N hD tol
  obtain ⟨y, high, sq⟩ := exists_polylog_speed_quadratic_threshold D (δ / Real.exp 1) N hD (by positivity)
  refine ⟨max (max x y) ((C + δ) / δ + 1), ?_⟩
  intro f r later positive speed V
  obtain ⟨big, enough⟩ := max_le_iff.mp later
  obtain ⟨xf, yf⟩ := max_le_iff.mp big
  have large := high.trans yf
  have one : 1 ≤ δ * V := (Real.one_le_exp_iff.mpr (by linarith : 0 ≤ f / 2)).trans (half f r xf positive speed)
  refine ⟨one, ?_, ?_⟩
  · rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith : 1 + f / 9 ≤ f / 2)).trans (half f r xf positive speed)
  intro S pos small close
  let L := (Complex.log S).re
  obtain ⟨low, up⟩ := abs_le.mp close
  change -1 ≤ L - f at low
  have deep : 2 ≤ L := by linarith
  have lpos : 0 < L := by linarith
  have vpos : 0 < V := by unfold V; positivity
  have first : S.re ≤ δ * V * L := by
    have le : C + δ ≤ L * δ := (div_le_iff₀ tol).mp (by linarith)
    linarith [mul_le_mul_of_nonneg_right le vpos.le]
  have next : 2 * ‖S‖ ≤ δ * V * L ^ 2 := by
    have num := sq f r yf speed
    have slope : 2 * r * Real.exp 1 ≤ δ * L ^ 2 := by
      have aux : 2 * r ≤ δ / Real.exp 1 * L ^ 2 :=
        (show 2 * r ≤ 16 * (1 + r) by linarith).trans (num.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ f - 2) (by linarith : f - 2 ≤ L) 2)
            (by positivity)))
      rw [div_mul_eq_mul_div] at aux
      exact (le_div_iff₀ (Real.exp_pos _)).mp aux
    have nz : S ≠ 0 := by intro eq; rw [eq, Complex.zero_re] at pos; exact lt_irrefl _ pos
    have bound : ‖S‖ ≤ Real.exp 1 * Real.exp f := by
      rw [← Real.exp_add, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr nz)]
      rw [Complex.log_re] at up
      linarith
    refine (mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    have t := mul_le_mul_of_nonneg_right slope vpos.le
    have replace : r * V = Real.exp f := by unfold V; field_simp
    linarith [congrArg (fun u : ℝ => u * Real.exp 1) replace]
  refine (sideGaugeBounds S pos deep).2.trans ((div_le_iff₀ (sq_pos_of_pos lpos)).mpr ?_)
  change S.re * L + 2 * ‖S‖ ≤ _
  linarith [mul_le_mul_of_nonneg_right first lpos.le]

#print axioms sideGaugeSmall

end Hilbert16.CleanRoom.Route
