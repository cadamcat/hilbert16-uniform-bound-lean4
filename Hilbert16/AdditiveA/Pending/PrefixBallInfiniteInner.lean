import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Bound of the infinite-anchor inner function on the middle room
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The complex logarithm of `1 + θ` is continuous on the closed ball of radius `3/32`. -/
private lemma continuousOn_log_one_add :
    ContinuousOn (fun θ : ℂ => Complex.log (1 + θ)) (Metric.closedBall (0 : ℂ) (3 / 32)) := by
  have hslit : ∀ θ ∈ Metric.closedBall (0 : ℂ) (3 / 32), (1 + θ) ∈ Complex.slitPlane := by
    intro θ hθ
    rw [Metric.mem_closedBall, dist_zero_right] at hθ
    have h1 : |θ.re| ≤ 3 / 32 := (Complex.abs_re_le_norm θ).trans hθ
    rw [Complex.mem_slitPlane_iff]
    left
    rw [Complex.add_re, Complex.one_re]
    linarith [neg_abs_le θ.re]
  exact (continuousOn_const.add continuousOn_id).clog hslit

/-- A unit power `(1 + θ)^α` is bounded on the closed ball of radius `3/32`. -/
private lemma exists_bound_unitPower (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℂ, ‖θ‖ ≤ 3 / 32 → ‖unitPower α θ‖ ≤ C := by
  have hcont : ContinuousOn (fun θ : ℂ => unitPower α θ) (Metric.closedBall (0 : ℂ) (3 / 32)) := by
    unfold unitPower
    exact (continuousOn_const.mul continuousOn_log_one_add).cexp
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (3 / 32)).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun θ hθ => ?_⟩
  exact (hC θ (by rw [Metric.mem_closedBall, dist_zero_right]; exact hθ)).trans (le_max_left _ _)

/-- The complex logarithm of `1 + θ` is bounded on the closed ball of radius `3/32`. -/
private lemma exists_bound_log_one_add :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℂ, ‖θ‖ ≤ 3 / 32 → ‖Complex.log (1 + θ)‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℂ) (3 / 32)).exists_bound_of_continuousOn continuousOn_log_one_add
  refine ⟨max C 0, le_max_right _ _, fun θ hθ => ?_⟩
  exact (hC θ (by rw [Metric.mem_closedBall, dist_zero_right]; exact hθ)).trans (le_max_left _ _)

/-- The inverse of `1 + θ` for a small perturbation. -/
private lemma norm_inv_one_add_le {θ : ℂ} (hθ : ‖θ‖ ≤ 3 / 32) : ‖(1 + θ)⁻¹‖ ≤ 32 / 29 := by
  have h : ‖(1 + θ) - θ‖ ≤ ‖1 + θ‖ + ‖θ‖ := norm_sub_le _ _
  rw [add_sub_cancel_right, norm_one] at h
  have hlow : 29 / 32 ≤ ‖1 + θ‖ := by linarith
  rw [norm_inv]
  calc ‖1 + θ‖⁻¹ ≤ (29 / 32 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlow
    _ = 32 / 29 := by norm_num

/-- The inverse outer clock on the middle room is at most `(1 + ‖y.1‖)^d (32/29)`. -/
private lemma norm_invClockQ_le (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (Y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hθ : ‖additiveThetaQ hmodel G Y‖ ≤ 3 / 32) :
    ‖invClockQ hmodel X G Y‖ ≤ (1 + ‖Y.1‖) ^ X.denominator * (32 / 29) := by
  unfold invClockQ
  rw [norm_mul, norm_pow]
  have h1 : ‖Y.1 (slotHQ m)‖ ≤ 1 + ‖Y.1‖ := by
    have := norm_le_pi_norm Y.1 (slotHQ m)
    linarith [norm_nonneg Y.1]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _) (norm_inv_one_add_le hθ)
    (norm_nonneg _) (by positivity)

/-- The tail of the five small arguments has norm at most the norm of the five arguments. -/
private lemma norm_chargeTail_le {s : Fin 5 → ℂ} {c : ℝ} (hc : 0 ≤ c) (hs : ‖s‖ ≤ c) :
    ‖chargeTail s‖ ≤ c := by
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun i => ?_
  fin_cases i
  · exact (norm_le_pi_norm s 2).trans hs
  · exact (norm_le_pi_norm s 3).trans hs
  · exact (norm_le_pi_norm s 4).trans hs

/-- The series in the tail variables of one formal coefficient is bounded by the geometric
series `∑ (1/2)^{|κ'|}` times the coefficient bound. -/
private lemma norm_chargeSeries_formal_le (X : AdditiveChargeData K model) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (G₂ : ℝ) (hG₂ : 0 ≤ G₂)
    (hfb : ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ X.room,
      ‖X.formal word sign n' π jQ jq κ w‖ ≤
        G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (∑ i, κ i))
    (jQ jq : ℕ) (α : Fin 2 → ℕ) (w : ComplexSpace a) (hw : w ∈ X.room)
    (ζ : Fin 3 → ℂ) (hζ : ‖ζ‖ ≤ 3 / 4 * X.radius) :
    ‖chargeSeries (fun κ' => X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ‖ ≤
      G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
        ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i) := by
  have hr : 0 < X.radius := X.radius_positive
  have hr' : X.radius ≠ 0 := hr.ne'
  have h2r : 0 < 2 * X.radius := by linarith
  have hsum_idx : ∀ κ' : Fin 3 → ℕ,
      (∑ i, (![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) i) = α 0 + α 1 + ∑ i, κ' i := by
    intro κ'
    simp [Fin.sum_univ_five, Fin.sum_univ_three]
    ring
  have hK0 : 0 ≤ G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg hG₂ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hC0 : 0 ≤ G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
      (2 * X.radius) ^ (α 0 + α 1) := div_nonneg hK0 (pow_nonneg h2r.le _)
  have hterm : ∀ κ' : Fin 3 → ℕ,
      ‖X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w * chargeMonomial ζ κ'‖ ≤
        G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
          (2 * X.radius) ^ (α 0 + α 1) * (1 / 2 : ℝ) ^ (∑ i, κ' i) := by
    intro κ'
    have h1 := hfb jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w hw
    rw [hsum_idx κ'] at h1
    have h2 : ‖chargeMonomial ζ κ'‖ ≤ (3 / 4 * X.radius) ^ (∑ i, κ' i) := by
      unfold chargeMonomial
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun idx _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm ζ idx).trans hζ) _
    have hs : (3 / 4 * X.radius) ^ (∑ i, κ' i) =
        (3 / 8 : ℝ) ^ (∑ i, κ' i) * (2 * X.radius) ^ (∑ i, κ' i) := by
      rw [← mul_pow]
      congr 1
      ring
    have hden : 0 ≤ (2 * X.radius) ^ (α 0 + α 1 + ∑ i, κ' i) := pow_nonneg h2r.le _
    rw [norm_mul]
    calc ‖X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w‖ * ‖chargeMonomial ζ κ'‖
        ≤ G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (α 0 + α 1 + ∑ i, κ' i) * (3 / 4 * X.radius) ^ (∑ i, κ' i) :=
          mul_le_mul h1 h2 (norm_nonneg _) (div_nonneg hK0 hden)
      _ = G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (α 0 + α 1) * (3 / 8 : ℝ) ^ (∑ i, κ' i) := by
          rw [pow_add (2 * X.radius) (α 0 + α 1) (∑ i, κ' i), hs]
          field_simp
      _ ≤ G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (α 0 + α 1) * (1 / 2 : ℝ) ^ (∑ i, κ' i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hC0
  have hsum : Summable (fun κ' : Fin 3 → ℕ =>
      G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
        (2 * X.radius) ^ (α 0 + α 1) * (1 / 2 : ℝ) ^ (∑ i, κ' i)) :=
    (summable_half_pow_sum 3).mul_left _
  have hnorm : Summable (fun κ' : Fin 3 → ℕ =>
      ‖X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w * chargeMonomial ζ κ'‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  unfold chargeSeries
  calc ‖∑' κ' : Fin 3 → ℕ, X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w *
          chargeMonomial ζ κ'‖
      ≤ ∑' κ' : Fin 3 → ℕ, ‖X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w *
          chargeMonomial ζ κ'‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' κ' : Fin 3 → ℕ, G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
          (2 * X.radius) ^ (α 0 + α 1) * (1 / 2 : ℝ) ^ (∑ i, κ' i) :=
          Summable.tsum_le_tsum hterm hnorm hsum
    _ = G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
          (2 * X.radius) ^ (α 0 + α 1) * ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i) :=
          tsum_mul_left

/-- The first `J` terms of the expansion in `q⁻¹`, with `J ≤ p ‖q‖` and `G₂ p ≤ 1/2`, are
bounded uniformly in `q`, because `jq! ‖q‖^{-jq} ≤ p^{jq}`. -/
private lemma norm_formalSum_le (X : AdditiveChargeData K model) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (G₂ : ℝ) (hG₂ : 0 < G₂)
    (hfb : ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ X.room,
      ‖X.formal word sign n' π jQ jq κ w‖ ≤
        G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (∑ i, κ i))
    (jQ : ℕ) (α : Fin 2 → ℕ) (w : ComplexSpace a) (hw : w ∈ X.room)
    (ζ : Fin 3 → ℂ) (hζ : ‖ζ‖ ≤ 3 / 4 * X.radius)
    (p : ℝ) (hp : 0 < p) (hGp : G₂ * p ≤ 1 / 2)
    (q : ℂ) (hq : 0 < ‖q‖) (J : ℕ) (hJ : (J : ℝ) ≤ p * ‖q‖) :
    ‖∑ jq ∈ Finset.range J, chargeSeries
        (fun κ' => X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ * q⁻¹ ^ jq‖ ≤
      2 * (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
        ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i)) := by
  have hr : 0 < X.radius := X.radius_positive
  have hS0 : 0 ≤ ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i) :=
    tsum_nonneg fun _ => by positivity
  have hP0 : 0 ≤ G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) := by
    exact div_nonneg (mul_nonneg (pow_nonneg hG₂.le _) (Nat.cast_nonneg _))
      (pow_nonneg (by linarith) _)
  have hPS0 : 0 ≤ G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
      ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i) := mul_nonneg hP0 hS0
  -- elementary bound: `G₂^jq jq! ‖q‖^{-jq} ≤ (G₂ p)^jq ≤ 2^{-jq}` for `jq < J`
  have hkey : ∀ jq ∈ Finset.range J,
      G₂ ^ jq * (jq.factorial : ℝ) * (‖q‖⁻¹) ^ jq ≤ (1 / 2 : ℝ) ^ jq := by
    intro jq hjq
    have hlt : jq < J := Finset.mem_range.mp hjq
    have hjq' : (jq : ℝ) ≤ p * ‖q‖ := le_trans (Nat.cast_le.mpr hlt.le) hJ
    have hratio : (jq : ℝ) * ‖q‖⁻¹ ≤ p := by
      rw [← div_eq_mul_inv, div_le_iff₀ hq]
      exact hjq'
    have hfac : (jq.factorial : ℝ) ≤ (jq : ℝ) ^ jq := by
      exact_mod_cast Nat.factorial_le_pow jq
    have hGjq : 0 ≤ G₂ ^ jq := pow_nonneg hG₂.le _
    have hinv : 0 ≤ (‖q‖⁻¹) ^ jq := by positivity
    calc G₂ ^ jq * (jq.factorial : ℝ) * (‖q‖⁻¹) ^ jq
        ≤ G₂ ^ jq * ((jq : ℝ) ^ jq) * (‖q‖⁻¹) ^ jq :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hGjq) hinv
      _ = G₂ ^ jq * ((jq : ℝ) * ‖q‖⁻¹) ^ jq := by rw [mul_pow]; ring
      _ ≤ G₂ ^ jq * p ^ jq :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio jq) hGjq
      _ = (G₂ * p) ^ jq := by rw [mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ jq := pow_le_pow_left₀ (mul_nonneg hG₂.le hp.le) hGp jq
  have hterm : ∀ jq ∈ Finset.range J,
      ‖chargeSeries (fun κ' => X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ *
          q⁻¹ ^ jq‖ ≤
        G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
          (∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i)) * (1 / 2 : ℝ) ^ jq := by
    intro jq hjq
    have hc := norm_chargeSeries_formal_le X word sign n' π G₂ hG₂.le hfb jQ jq α w hw ζ hζ
    have hpow : G₂ ^ (jQ + jq + 1) = G₂ ^ (jQ + 1) * G₂ ^ jq := by
      rw [← pow_add]
      congr 1
      ring
    rw [norm_mul, norm_pow, norm_inv]
    have hinv : 0 ≤ (‖q‖⁻¹) ^ jq := by positivity
    calc _ ≤ (G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (α 0 + α 1) * ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i)) *
          (‖q‖⁻¹) ^ jq := mul_le_mul_of_nonneg_right hc hinv
      _ = (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
            (∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i))) *
          (G₂ ^ jq * (jq.factorial : ℝ) * (‖q‖⁻¹) ^ jq) := by
          rw [hpow]
          ring
      _ ≤ (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
            (∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i))) * (1 / 2 : ℝ) ^ jq :=
          mul_le_mul_of_nonneg_left (hkey jq hjq) (mul_nonneg hP0 hS0)
  have hgeom : ∑ jq ∈ Finset.range J, (1 / 2 : ℝ) ^ jq ≤ 2 := by
    have h := Summable.sum_le_tsum (Finset.range J) (fun _ _ => by positivity)
      summable_geometric_two
    rw [tsum_geometric_two] at h
    exact h
  calc ‖∑ jq ∈ Finset.range J, chargeSeries
        (fun κ' => X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ * q⁻¹ ^ jq‖
      ≤ ∑ jq ∈ Finset.range J, ‖chargeSeries
          (fun κ' => X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ *
            q⁻¹ ^ jq‖ := norm_sum_le _ _
    _ ≤ ∑ jq ∈ Finset.range J, (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
            (∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i))) * (1 / 2 : ℝ) ^ jq :=
          Finset.sum_le_sum hterm
    _ = (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
            (∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i))) *
          ∑ jq ∈ Finset.range J, (1 / 2 : ℝ) ^ jq := by rw [Finset.mul_sum]
    _ ≤ (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
            (∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i))) * 2 :=
          mul_le_mul_of_nonneg_left hgeom hPS0
    _ = 2 * (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
            (∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i))) := mul_comm _ _

/-- For fixed `jQ` and `α`, the infinite-anchor coefficient is bounded uniformly on the reduced
inner room, on the tail ball and on a compact set `W` of bounded arguments inside the room.
Near the boundary of the reduced room (`‖q‖` below `2/p`) the bound comes from compactness; for
large `‖q‖` it comes from the finite expansion in `q⁻¹` with `J = ⌊p ‖q‖⌋₊` terms. -/
private lemma exists_infinite_index_bound (X : AdditiveChargeData K model) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (jQ : ℕ) (α : Fin 2 → ℕ)
    (W : Set (ComplexSpace a)) (hWc : IsCompact W) (hWr : W ⊆ X.room) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℂ, q ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign →
      ∀ ζ ∈ Metric.closedBall (0 : Fin 3 → ℂ) (3 / 4 * X.radius), ∀ w ∈ W,
        ‖X.infinite word sign n' π jQ α q ζ w‖ ≤ M := by
  have hr : 0 < X.radius := X.radius_positive
  have hth : 1 < X.threshold := X.threshold_large
  have hang : 0 < X.angle := X.angle_positive
  have h2r : 0 < 2 * X.radius := by linarith
  obtain ⟨G₁, p₀, hG₁, hp₀, hpf⟩ := X.infinite_formal word sign n' π α
  obtain ⟨G₂, hG₂, hfb⟩ := X.formal_bound word sign n' π
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = min p₀ (1 / (2 * G₂)) := ⟨_, rfl⟩
  have hG₂inv : 0 < 1 / (2 * G₂) := div_pos one_pos (by linarith)
  have hp : 0 < p := by rw [hp_def]; exact lt_min hp₀ hG₂inv
  have hpp₀ : p ≤ p₀ := by rw [hp_def]; exact min_le_left _ _
  have hpG : G₂ * p ≤ 1 / 2 := by
    have h : p ≤ 1 / (2 * G₂) := by rw [hp_def]; exact min_le_right _ _
    calc G₂ * p ≤ G₂ * (1 / (2 * G₂)) := mul_le_mul_of_nonneg_left h hG₂.le
      _ = 1 / 2 := by field_simp
  obtain ⟨decay, constant, hdec, hcon, hbd⟩ := hpf p hp hpp₀
  obtain ⟨Q1, hQ1⟩ : ∃ Q1 : ℝ, Q1 = 2 / p := ⟨_, rfl⟩
  have hQ1pos : 0 < Q1 := by rw [hQ1]; exact div_pos two_pos hp
  have hQ1p : p * Q1 = 2 := by rw [hQ1]; field_simp
  -- the reduced inner room lies in the inner room
  have hred : ∀ q ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign,
      q ∈ additiveInnerRoom X.threshold X.angle sign := by
    rintro q ⟨h1, h2⟩
    have hre : 0 < q.re := by linarith
    have hpos : 0 < X.angle * q.re := mul_pos hang hre
    exact ⟨by linarith, by linarith⟩
  -- the compact set of the bounded part of the reduced room
  obtain ⟨Kc, hKc_def⟩ : ∃ Kc : Set ℂ, Kc = Metric.closedBall (0 : ℂ) Q1 ∩
      {q : ℂ | X.threshold + 1 / 2 ≤ q.re ∧
        -(3 / 4 * X.angle * q.re) ≤ (if sign then q.im else -q.im)} := ⟨_, rfl⟩
  have hKc_c : IsCompact Kc := by
    rw [hKc_def]
    refine (isCompact_closedBall (0 : ℂ) Q1).inter_right ?_
    rw [Set.ofPred_and]
    refine IsClosed.inter (isClosed_le continuous_const Complex.continuous_re) ?_
    refine isClosed_le (continuous_const.mul Complex.continuous_re).neg ?_
    cases sign <;> first
      | exact Complex.continuous_im.neg
      | exact Complex.continuous_im
  have hKsub : ∀ q ∈ Kc, q ∈ additiveInnerRoom X.threshold X.angle sign := by
    intro q hq
    rw [hKc_def] at hq
    obtain ⟨_, hB⟩ := hq
    obtain ⟨h1, h2⟩ := hB
    have hre : 0 < q.re := by linarith
    have hpos : 0 < X.angle * q.re := mul_pos hang hre
    exact ⟨by linarith, by linarith⟩
  obtain ⟨S, hS_def⟩ : ∃ S : Set (ℂ × (Fin 3 → ℂ) × ComplexSpace a),
      S = Kc ×ˢ (Metric.closedBall (0 : Fin 3 → ℂ) (3 / 4 * X.radius) ×ˢ W) := ⟨_, rfl⟩
  have hS_c : IsCompact S := by
    rw [hS_def]
    exact hKc_c.prod ((isCompact_closedBall _ _).prod hWc)
  have hS_sub : S ⊆ additiveInnerRoom X.threshold X.angle sign ×ˢ
      Metric.ball (0 : Fin 3 → ℂ) X.radius ×ˢ X.room := by
    rw [hS_def]
    rintro ⟨q, ζ, w⟩ ⟨hq, hζ, hw⟩
    refine ⟨hKsub q hq, ?_, hWr hw⟩
    have hζn : ‖ζ‖ ≤ 3 / 4 * X.radius := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hf_cont : ContinuousOn (fun z : ℂ × (Fin 3 → ℂ) × ComplexSpace a =>
      X.infinite word sign n' π jQ α z.1 z.2.1 z.2.2) S :=
    (X.infinite_analytic word sign n' π jQ α).continuousOn.mono hS_sub
  obtain ⟨Cb, hCb⟩ := hS_c.exists_bound_of_continuousOn hf_cont
  -- the constant of the large-`‖q‖` expansion
  obtain ⟨Ml, hMl⟩ : ∃ Ml : ℝ, Ml = 2 * (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) /
      (2 * X.radius) ^ (α 0 + α 1) * ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i)) +
      constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) := ⟨_, rfl⟩
  have hMl0 : 0 ≤ Ml := by
    rw [hMl]
    have hS0 : 0 ≤ ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i) :=
      tsum_nonneg fun _ => by positivity
    have hP0 : 0 ≤ G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) :=
      div_nonneg (mul_nonneg (pow_nonneg hG₂.le _) (Nat.cast_nonneg _)) (pow_nonneg h2r.le _)
    have hE : 0 ≤ constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) :=
      mul_nonneg (mul_nonneg hcon.le (pow_nonneg hG₁.le _)) (Nat.cast_nonneg _)
    linarith [mul_nonneg hP0 hS0]
  refine ⟨max Cb Ml, le_max_of_le_right hMl0, fun q hq ζ hζ w hw => ?_⟩
  have hζn : ‖ζ‖ ≤ 3 / 4 * X.radius := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hζ
  rcases lt_or_ge ‖q‖ Q1 with hsmall | hlarge
  · -- bounded part: compactness
    obtain ⟨hq1, hq2⟩ := hq
    have hmem : (q, ζ, w) ∈ S := by
      rw [hS_def]
      refine ⟨?_, hζ, hw⟩
      rw [hKc_def]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact hsmall.le
      · exact ⟨hq1.le, hq2.le⟩
    exact (hCb (q, ζ, w) hmem).trans (le_max_left _ _)
  · -- large part: finite expansion in `q⁻¹`
    have hq0 : 0 < ‖q‖ := lt_of_lt_of_le hQ1pos hlarge
    have hx2 : 2 ≤ p * ‖q‖ := by
      calc (2 : ℝ) = p * Q1 := hQ1p.symm
        _ ≤ p * ‖q‖ := mul_le_mul_of_nonneg_left hlarge hp.le
    obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = ⌊p * ‖q‖⌋₊ := ⟨_, rfl⟩
    have hJx : (J : ℝ) ≤ p * ‖q‖ := by
      rw [hJdef]
      exact Nat.floor_le (by linarith)
    have hJ1 : (1 : ℝ) ≤ J := by
      have h1 : 1 ≤ J := by
        rw [hJdef]
        exact Nat.le_floor (by push_cast; linarith)
      exact_mod_cast h1
    have hxJ : p * ‖q‖ ≤ 2 * (J : ℝ) := by
      have h := Nat.lt_floor_add_one (p * ‖q‖)
      rw [← hJdef] at h
      linarith
    have hq_full := hred q hq
    have hζball : ζ ∈ Metric.ball (0 : Fin 3 → ℂ) X.radius := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hbd_q := hbd jQ q ζ w hq_full hζball (hWr hw) J hxJ hJx
    have hsum := norm_formalSum_le X word sign n' π G₂ hG₂ hfb jQ α w (hWr hw) ζ hζn p hp hpG q
      hq0 J hJx
    obtain ⟨T, hT⟩ : ∃ T : ℂ, T = ∑ jq ∈ Finset.range J, chargeSeries
        (fun κ' => X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ * q⁻¹ ^ jq :=
      ⟨_, rfl⟩
    have hT_bd : ‖T‖ ≤ 2 * (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) /
        (2 * X.radius) ^ (α 0 + α 1) * ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i)) := by
      rw [hT]
      exact hsum
    have hdiff : ‖X.infinite word sign n' π jQ α q ζ w - T‖ ≤
        constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖)) := by
      rw [hT]
      exact hbd_q
    have hexp : Real.exp (-(decay * ‖q‖)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hdec.le (norm_nonneg q)))
    have hE0 : 0 ≤ constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) :=
      mul_nonneg (mul_nonneg hcon.le (pow_nonneg hG₁.le _)) (Nat.cast_nonneg _)
    have hdiff' : ‖X.infinite word sign n' π jQ α q ζ w - T‖ ≤
        constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) := by
      refine hdiff.trans ?_
      calc constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))
          ≤ constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hexp hE0
        _ = constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) := mul_one _
    have hsplit : ‖X.infinite word sign n' π jQ α q ζ w‖ ≤
        ‖X.infinite word sign n' π jQ α q ζ w - T‖ + ‖T‖ := by
      have h := norm_add_le (X.infinite word sign n' π jQ α q ζ w - T) T
      rwa [sub_add_cancel] at h
    have hfin : ‖X.infinite word sign n' π jQ α q ζ w‖ ≤ Ml := by
      rw [hMl]
      linarith
    exact hfin.trans (le_max_right _ _)

/- Proof sketch. Fix `jQ, κ0, κ1 < B`, `α := ![κ0, κ1]`; write `q := y.2.1`,
`ζ' := chargeTail (additiveSmallArgs …)` (`‖ζ'‖ ≤ 3/4 X.radius`), `w := chartBoundedOrd G y.2.2`
(in `X.room` and in the compact image of `closedBall (complexify b) (3ρ/2)`, `ρ := additiveOrdRadius X G`,
as in the proof of `analyticOnNhd_additivePrefixValue_of_not_weighted`). Note
`additiveInnerRoom (X.threshold + 1/2) (3/4 X.angle) sign ⊆ additiveInnerRoom X.threshold X.angle sign`.
(i) Large `‖q‖`: from `X.infinite_formal word sign n' π α` take `G₁ proportion₀`, then
`proportion := min proportion₀ (1 / (2 G₂))` with `G₂` from `X.formal_bound word sign n' π`, and its
`decay constant`; for `‖q‖ ≥ Q₁ := 2 / proportion` let `J := ⌊proportion ‖q‖⌋₊` (then
`proportion ‖q‖ ≤ 2 J ≤ 2 proportion ‖q‖`). Each `chargeSeries (fun κ' => X.formal … jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ'`
is at most `8 G₂^(jQ+jq+1) jQ! jq! / (2 X.radius)^(κ0+κ1)` (termwise `formal_bound`,
`‖ζ'^κ'‖ ≤ (X.radius)^|κ'|`, `summable_half_pow_sum`, `norm_tsum_le_tsum_norm`), and
`jq! ‖q‖^(-jq) ≤ (jq / ‖q‖)^jq ≤ proportion^jq`, so the sum over `jq < J` is at most
`16 G₂^(jQ+1) jQ! / (2 X.radius)^(κ0+κ1)`; add the remainder `constant G₁^(jQ+1) jQ!`.
(ii) Bounded `‖q‖ ≤ Q₁`: the closure of `{q ∈ additiveInnerRoom (X.threshold + 1/2) (3/4 X.angle) sign, ‖q‖ ≤ Q₁}`
lies in `additiveInnerRoom X.threshold X.angle sign` and is compact; with `closedBall 0 (3/4 X.radius)`
and the compact image of `w`, `X.infinite_analytic` gives a bound by compactness
(`IsCompact.exists_bound_of_continuousOn` on the product).
The remaining factors as in `exists_additiveBoundedInner_bound`: unit powers and logarithmic factors
bounded on the middle room, `‖smallArgs‖ ≤ 3/4 X.radius`,
`‖invClockQ‖ ≤ ‖y.1‖^X.denominator · 32/29`; so `c := X.denominator * B`.
Source: `06-additive.tex:1279–1312,1370–1384`. -/
/-- The infinite-anchor inner function of a primary inner clock grows at most polynomially in the
slots on the middle room, for inner clocks in the reduced inner room.
Source: `06-additive.tex:1279–1312,1370–1384`. -/
theorem exists_additiveInfiniteInner_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ) :
    ∃ M c : ℝ, 0 ≤ M ∧ 0 ≤ c ∧ ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n),
      (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G →
      y.2.1 ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign →
      ‖additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp B y‖ ≤
        M * (1 + ‖y.1‖) ^ c := by
  have hρ : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  have hr : 0 < X.radius := X.radius_positive
  -- the bounded arguments of the middle room form a compact set inside the room
  obtain ⟨W, hWdef⟩ : ∃ W : Set (ComplexSpace a),
      W = chartBoundedOrd G '' Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) :=
    ⟨_, rfl⟩
  have hsub_ball : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
      additiveGeomOrdDomain X G := by
    intro w hw
    rw [Metric.mem_closedBall] at hw
    unfold additiveGeomOrdDomain
    rw [Metric.mem_ball]
    linarith
  have hcont : ContinuousOn (chartBoundedOrd G)
      (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) := by
    intro w hw
    have htarget := additiveGeomOrdDomain_subset_target X G (hsub_ball hw)
    exact (analyticAt_chartBoundedOrd G (fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)).continuousAt.continuousWithinAt
  have hWc : IsCompact W := by
    rw [hWdef]
    exact (isCompact_closedBall _ _).image_of_continuousOn hcont
  have hWr : W ⊆ X.room := by
    rw [hWdef]
    rintro _ ⟨w, hw, rfl⟩
    exact (additiveGeomOrdDomain_subset_target X G (hsub_ball hw)).1.2
  -- background coefficients are bounded on the geometric ordinary domain
  have hbg : ∀ w ∈ additiveGeomOrdDomain X G, ∀ l : Fin m,
      ‖(additiveChartExtension G).background w l‖ ≤ D.backgroundBound + 1 := by
    intro w hw l
    exact le_of_lt ((additiveGeomOrdDomain_subset_target X G hw).2.1 l)
  -- the logarithmic unit factors on the middle room
  obtain ⟨Lg, hLg0, hLg⟩ := exists_bound_log_one_add
  obtain ⟨Lin, hLin0, hLin⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ Y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n,
      Y.2 ∈ additiveGeomOrdDomain X G → ‖additiveThetaInner G Y‖ ≤ 3 / 32 →
        ‖unitLogFactorInner G r0 Y‖ ≤ L :=
    ⟨|Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0)))| +
        |D.backgroundBound + 1| + Lg,
      add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hLg0,
      fun Y hY hθ => by
        unfold unitLogFactorInner
        dsimp only
        refine le_trans (norm_add_le _ _)
          (add_le_add (le_trans (norm_add_le _ _) (add_le_add ?_ ?_)) ?_)
        · exact le_of_eq (by rw [Complex.norm_real, Real.norm_eq_abs])
        · exact le_trans (hbg Y.2 hY _) (le_abs_self _)
        · exact hLg _ hθ⟩
  obtain ⟨Lq, hLq0, hLq⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ Y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n,
      Y.2 ∈ additiveGeomOrdDomain X G → ‖additiveThetaQ hmodel G Y‖ ≤ 3 / 32 →
        ‖unitLogFactorQ hmodel G Y‖ ≤ L :=
    ⟨|Real.log (additiveOuterLeadCoeff hmodel G)| + |D.backgroundBound + 1| + Lg,
      add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hLg0,
      fun Y hY hθ => by
        unfold unitLogFactorQ
        refine le_trans (norm_add_le _ _)
          (add_le_add (le_trans (norm_add_le _ _) (add_le_add ?_ ?_)) ?_)
        · exact le_of_eq (by rw [Complex.norm_real, Real.norm_eq_abs])
        · exact le_trans (hbg Y.2 hY _) (le_abs_self _)
        · exact hLg _ hθ⟩
  -- the explicit unit prefactor on the middle room
  obtain ⟨C1, hC1nn, hC1⟩ := exists_bound_unitPower ((π.1 : ℝ) / (X.denominator : ℝ))
  obtain ⟨C2, hC2nn, hC2⟩ := exists_bound_unitPower ((π.2.1 : ℝ) / (X.denominator : ℝ))
  obtain ⟨Lp, hLp0, hLp⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ Y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n,
      Y.2 ∈ additiveGeomOrdDomain X G → ‖additiveThetaQ hmodel G Y‖ ≤ 3 / 32 →
        ‖additiveThetaInner G Y‖ ≤ 3 / 32 →
        ‖largePrefactorUnit hmodel X G r0 π uExp vExp Y‖ ≤ L :=
    ⟨C1 * C2 * Lin ^ uExp * Lq ^ vExp,
      mul_nonneg (mul_nonneg (mul_nonneg hC1nn hC2nn) (pow_nonneg hLin0 _)) (pow_nonneg hLq0 _),
      fun Y hY hθQ hθin => by
        unfold largePrefactorUnit
        dsimp only
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
        exact mul_le_mul
          (mul_le_mul
            (mul_le_mul (hC1 _ hθin) (hC2 _ hθQ) (norm_nonneg _) hC1nn)
            (pow_le_pow_left₀ (norm_nonneg _) (hLin Y hY hθin) uExp)
            (pow_nonneg (norm_nonneg _) _) (mul_nonneg hC1nn hC2nn))
          (pow_le_pow_left₀ (norm_nonneg _) (hLq Y hY hθQ) vExp)
          (pow_nonneg (norm_nonneg _) _)
          (mul_nonneg (mul_nonneg hC1nn hC2nn) (pow_nonneg hLin0 _))⟩
  -- the bounds of the infinite-anchor coefficients, indexed by `jQ` and `α`
  have hidx : ∀ (jQ : ℕ) (α : Fin 2 → ℕ), ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℂ,
      q ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign →
        ∀ ζ ∈ Metric.closedBall (0 : Fin 3 → ℂ) (3 / 4 * X.radius), ∀ w ∈ W,
          ‖X.infinite word sign n' π jQ α q ζ w‖ ≤ M :=
    fun jQ α => exists_infinite_index_bound X word sign n' π jQ α W hWc hWr
  choose Mf hMf0 hMf using hidx
  refine ⟨Lp * (∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
      Mf jQ ![κ0, κ1]) * ((max 1 X.radius) ^ B * (max 1 X.radius) ^ B * (32 / 29) ^ B),
    ((X.denominator * B : ℕ) : ℝ), ?_, by positivity, ?_⟩
  · refine mul_nonneg (mul_nonneg hLp0 (Finset.sum_nonneg fun jQ _ =>
      Finset.sum_nonneg fun κ0 _ => Finset.sum_nonneg fun κ1 _ => hMf0 _ _)) ?_
    have hE1 : (0 : ℝ) ≤ max 1 X.radius := by
      have := le_max_left (1 : ℝ) X.radius
      linarith
    positivity
  intro y hmid hq
  obtain ⟨hball, hθQ, hθq, hsa⟩ := hmid
  have hY2 : y.2.2 ∈ additiveGeomOrdDomain X G := hsub_ball (Metric.ball_subset_closedBall hball)
  have hLp_bd := hLp (y.1, y.2.2) hY2 hθQ hθq
  have hζ'n : ‖chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))‖ ≤ 3 / 4 * X.radius :=
    norm_chargeTail_le (by linarith) hsa
  have hζ'mem : chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)) ∈
      Metric.closedBall (0 : Fin 3 → ℂ) (3 / 4 * X.radius) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hζ'n
  have hw_mem : chartBoundedOrd G y.2.2 ∈ W := by
    rw [hWdef]
    exact ⟨y.2.2, Metric.ball_subset_closedBall hball, rfl⟩
  have hζ_le : ∀ i : Fin 5, ‖additiveSmallArgs hmodel X G (y.1, y.2.2) i‖ ≤ max 1 X.radius := by
    intro i
    have h1 := (norm_le_pi_norm (additiveSmallArgs hmodel X G (y.1, y.2.2)) i).trans hsa
    have h2 := le_max_right (1 : ℝ) X.radius
    linarith
  have hIq := norm_invClockQ_le hmodel X G (y.1, y.2.2) hθQ
  have hA1 : (1 : ℝ) ≤ 1 + ‖y.1‖ := by linarith [norm_nonneg y.1]
  have hE1 : (1 : ℝ) ≤ max 1 X.radius := le_max_left _ _
  have hE0 : (0 : ℝ) ≤ max 1 X.radius := by linarith
  have hterm : ∀ jQ ∈ Finset.range B, ∀ κ0 ∈ Finset.range B, ∀ κ1 ∈ Finset.range B,
      ‖X.infinite word sign n' π jQ ![κ0, κ1] y.2.1
          (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))) (chartBoundedOrd G y.2.2) *
        (additiveSmallArgs hmodel X G (y.1, y.2.2) 0) ^ κ0 *
        (additiveSmallArgs hmodel X G (y.1, y.2.2) 1) ^ κ1 *
        invClockQ hmodel X G (y.1, y.2.2) ^ jQ‖ ≤
      Mf jQ ![κ0, κ1] * ((max 1 X.radius) ^ B * (max 1 X.radius) ^ B * (32 / 29) ^ B *
        (1 + ‖y.1‖) ^ (X.denominator * B)) := by
    intro jQ hjQ κ0 hκ0 κ1 hκ1
    have hjQB : jQ ≤ B := le_of_lt (Finset.mem_range.mp hjQ)
    have hκ0B : κ0 ≤ B := le_of_lt (Finset.mem_range.mp hκ0)
    have hκ1B : κ1 ≤ B := le_of_lt (Finset.mem_range.mp hκ1)
    have hA : ‖X.infinite word sign n' π jQ ![κ0, κ1] y.2.1
        (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))) (chartBoundedOrd G y.2.2)‖ ≤
        Mf jQ ![κ0, κ1] :=
      hMf jQ ![κ0, κ1] y.2.1 hq _ hζ'mem _ hw_mem
    have hp0 : ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 0‖ ^ κ0 ≤ (max 1 X.radius) ^ B :=
      (pow_le_pow_left₀ (norm_nonneg _) (hζ_le 0) κ0).trans (pow_le_pow_right₀ hE1 hκ0B)
    have hp1 : ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 1‖ ^ κ1 ≤ (max 1 X.radius) ^ B :=
      (pow_le_pow_left₀ (norm_nonneg _) (hζ_le 1) κ1).trans (pow_le_pow_right₀ hE1 hκ1B)
    have hb1 : (1 : ℝ) ≤ (1 + ‖y.1‖) ^ X.denominator * (32 / 29) := by
      have h1 : (1 : ℝ) ≤ (1 + ‖y.1‖) ^ X.denominator := one_le_pow₀ hA1
      linarith
    have hq1 : ‖invClockQ hmodel X G (y.1, y.2.2)‖ ^ jQ ≤
        ((1 + ‖y.1‖) ^ X.denominator * (32 / 29)) ^ B :=
      (pow_le_pow_left₀ (norm_nonneg _) hIq jQ).trans (pow_le_pow_right₀ hb1 hjQB)
    have hq2 : ((1 + ‖y.1‖) ^ X.denominator * (32 / 29)) ^ B =
        (1 + ‖y.1‖) ^ (X.denominator * B) * (32 / 29) ^ B := by
      rw [mul_pow, ← pow_mul]
    have hMf0' := hMf0 jQ ![κ0, κ1]
    simp only [norm_mul, norm_pow]
    have h2 := mul_le_mul hA hp0 (by positivity) hMf0'
    have h3 := mul_le_mul h2 hp1 (by positivity)
      (mul_nonneg hMf0' (pow_nonneg hE0 _))
    have h4 := mul_le_mul h3 hq1 (by positivity)
      (mul_nonneg (mul_nonneg hMf0' (pow_nonneg hE0 _)) (pow_nonneg hE0 _))
    refine h4.trans (le_of_eq ?_)
    rw [hq2]
    ring
  have hsum_bd : ‖∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
      X.infinite word sign n' π jQ ![κ0, κ1] y.2.1
          (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))) (chartBoundedOrd G y.2.2) *
        (additiveSmallArgs hmodel X G (y.1, y.2.2) 0) ^ κ0 *
        (additiveSmallArgs hmodel X G (y.1, y.2.2) 1) ^ κ1 *
        invClockQ hmodel X G (y.1, y.2.2) ^ jQ‖ ≤
      ∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
        Mf jQ ![κ0, κ1] * ((max 1 X.radius) ^ B * (max 1 X.radius) ^ B * (32 / 29) ^ B *
          (1 + ‖y.1‖) ^ (X.denominator * B)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun jQ hjQ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ0 hκ0 => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ1 hκ1 => ?_)
    exact hterm jQ hjQ κ0 hκ0 κ1 hκ1
  have hfac : ∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
      Mf jQ ![κ0, κ1] * ((max 1 X.radius) ^ B * (max 1 X.radius) ^ B * (32 / 29) ^ B *
        (1 + ‖y.1‖) ^ (X.denominator * B)) =
      (∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
        Mf jQ ![κ0, κ1]) * ((max 1 X.radius) ^ B * (max 1 X.radius) ^ B * (32 / 29) ^ B *
        (1 + ‖y.1‖) ^ (X.denominator * B)) := by
    simp only [Finset.sum_mul]
  unfold additiveInfiniteInner
  rw [norm_mul]
  refine (mul_le_mul hLp_bd (hsum_bd.trans_eq hfac) (norm_nonneg _) hLp0).trans (le_of_eq ?_)
  rw [Real.rpow_natCast]
  ring

end Hilbert16.AdditiveA
