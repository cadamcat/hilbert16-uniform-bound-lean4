import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Sup bound of the endpoint layers on the polygon
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem convexCombination_mem_Icc {x a b σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) x)
    (hb : b ∈ Icc (0 : ℝ) x) :
    (1 - σ) * a + σ * b ∈ Icc (0 : ℝ) x := by
  constructor
  · exact add_nonneg (mul_nonneg (by linarith [hσ.2]) ha.1)
      (mul_nonneg hσ.1 hb.1)
  · calc
      (1 - σ) * a + σ * b ≤ (1 - σ) * x + σ * x :=
        add_le_add (mul_le_mul_of_nonneg_left ha.2 (by linarith [hσ.2]))
          (mul_le_mul_of_nonneg_left hb.2 hσ.1)
      _ = x := by ring

private theorem polygonPoint_re_mem_Icc {T : ℝ} (hT : 5 ≤ T) {q : ℂ}
    (hq : q ∈ clockSector T 3) (j : Fin 3) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (polygonPoint q j σ).re ∈ Icc (0 : ℝ) q.re := by
  change T < q.re ∧ 3 * Real.log ‖q‖ < q.re at hq
  have hqpos : 0 < q.re := lt_trans (by linarith : (0 : ℝ) < T) hq.1
  have hlogpos : 0 < Real.log ‖q‖ := by
    apply Real.log_pos
    have hqnorm : 1 < ‖q‖ := by
      calc
        (1 : ℝ) < T := by linarith
        _ < q.re := hq.1
        _ ≤ ‖q‖ := Complex.re_le_norm q
    exact hqnorm
  have hlog_le : Real.log ‖q‖ ≤ q.re := by
    nlinarith [hlogpos, hq.2]
  have hlog : Real.log ‖q‖ ∈ Icc (0 : ℝ) q.re := ⟨le_of_lt hlogpos, hlog_le⟩
  have hqIcc : q.re ∈ Icc (0 : ℝ) q.re := ⟨le_of_lt hqpos, le_rfl⟩
  fin_cases j
  · simpa [polygonPoint, polygonStart, polygonVelocity, polygonOffset, Complex.log_re] using
      (convexCombination_mem_Icc hσ ⟨le_rfl, le_of_lt hqpos⟩ hlog)
  · have hmiddle := convexCombination_mem_Icc hσ hlog
      (show q.re - Real.log ‖q‖ ∈ Icc (0 : ℝ) q.re from
        ⟨by linarith [hlog.1, hlog.2], by linarith [hlog.1]⟩)
    have hEq : (polygonPoint q 1 σ).re =
        (1 - σ) * Real.log ‖q‖ + σ * (q.re - Real.log ‖q‖) := by
      simp [polygonPoint, polygonStart, polygonVelocity, polygonOffset, Complex.log_re]
      ring
    change (polygonPoint q 1 σ).re ∈ Icc (0 : ℝ) q.re
    rw [hEq]
    exact hmiddle
  · have hlast := convexCombination_mem_Icc hσ
      (show q.re - Real.log ‖q‖ ∈ Icc (0 : ℝ) q.re from
        ⟨by linarith [hlog.1, hlog.2], by linarith [hlog.1]⟩) hqIcc
    have hEq : (polygonPoint q 2 σ).re =
        (1 - σ) * (q.re - Real.log ‖q‖) + σ * q.re := by
      simp [polygonPoint, polygonStart, polygonVelocity, polygonOffset, Complex.log_re]
      ring
    change (polygonPoint q 2 σ).re ∈ Icc (0 : ℝ) q.re
    rw [hEq]
    exact hlast

private theorem norm_exp_neg_nat_mul_le_one {n : ℕ} {z : ℂ}
    (hz : 0 ≤ z.re) : ‖Complex.exp (-(n : ℂ) * z)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hreal : (-(n : ℂ) * z).re = -((n : ℝ) * z.re) := by
    simp [Complex.mul_re]
  rw [hreal]
  have hnonneg : 0 ≤ (n : ℝ) * z.re := mul_nonneg (Nat.cast_nonneg _) hz
  calc
    Real.exp (-((n : ℝ) * z.re)) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

/- Proof sketch. `re (log q) = log ‖q‖ ∈ [0, re q / 3]` since `‖q‖ ≥ re q > 5` and `3 log ‖q‖ < re q`. On every segment `0 ≤ re D ≤ re q` (segment 1: `re D = (1-σ) log ‖q‖ + σ (re q - log ‖q‖)`). Hence `‖exp (-a D)‖ = exp (-a re D) ≤ 1` and `‖exp (-b (q - D))‖ ≤ 1` for natural weights. Each left coordinate has norm `≤ ‖w.1‖`, each right one `≤ ‖w.2.1‖`; the norm of `Fin.append` is the maximum (`pi_norm_le_iff_of_nonneg`, `Fin.addCases`). -/
/-- On the layer polygon both endpoint layers are bounded by their amplitudes. -/
theorem layerFastProfile_norm_le (S : LayerSpec) {T : ℝ} (hT : 5 ≤ T) {q : ℂ}
    (hq : q ∈ clockSector T 3) (j : Fin 3) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (w : LayerBoundedPoint S) :
    ‖layerFastProfile S q (polygonPoint q j σ) w‖ ≤ max ‖w.1‖ ‖w.2.1‖ := by
  let D := polygonPoint q j σ
  have hD : D.re ∈ Icc (0 : ℝ) q.re := polygonPoint_re_mem_Icc hT hq j hσ
  have hqD : 0 ≤ (q - D).re := by
    change 0 ≤ q.re - D.re
    exact sub_nonneg.mpr hD.2
  have hleft (i : Fin S.left.count) :
      ‖w.1 i * Complex.exp (-(S.left.weight i : ℂ) * D)‖ ≤ max ‖w.1‖ ‖w.2.1‖ := by
    calc
      ‖w.1 i * Complex.exp (-(S.left.weight i : ℂ) * D)‖ =
          ‖w.1 i‖ * ‖Complex.exp (-(S.left.weight i : ℂ) * D)‖ := norm_mul _ _
      _ ≤ ‖w.1 i‖ * 1 := mul_le_mul_of_nonneg_left
          (norm_exp_neg_nat_mul_le_one hD.1) (norm_nonneg _)
      _ ≤ ‖w.1‖ := by simpa only [mul_one] using norm_le_pi_norm w.1 i
      _ ≤ max ‖w.1‖ ‖w.2.1‖ := le_max_left _ _
  have hright (i : Fin S.right.count) :
      ‖w.2.1 i * Complex.exp (-(S.right.weight i : ℂ) * (q - D))‖ ≤
        max ‖w.1‖ ‖w.2.1‖ := by
    calc
      ‖w.2.1 i * Complex.exp (-(S.right.weight i : ℂ) * (q - D))‖ =
          ‖w.2.1 i‖ * ‖Complex.exp (-(S.right.weight i : ℂ) * (q - D))‖ := norm_mul _ _
      _ ≤ ‖w.2.1 i‖ * 1 := mul_le_mul_of_nonneg_left
          (norm_exp_neg_nat_mul_le_one hqD) (norm_nonneg _)
      _ ≤ ‖w.2.1‖ := by simpa only [mul_one] using norm_le_pi_norm w.2.1 i
      _ ≤ max ‖w.1‖ ‖w.2.1‖ := le_max_right _ _
  change ‖Fin.append
    (fun i => w.1 i * Complex.exp (-(S.left.weight i : ℂ) * polygonPoint q j σ))
    (fun i => w.2.1 i * Complex.exp (-(S.right.weight i : ℂ) *
      (q - polygonPoint q j σ)))‖ ≤ max ‖w.1‖ ‖w.2.1‖
  rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))]
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro i
    simpa only [Fin.append_left] using hleft i
  · intro i
    simpa only [Fin.append_right] using hright i

end Hilbert16.OneRateLayers
