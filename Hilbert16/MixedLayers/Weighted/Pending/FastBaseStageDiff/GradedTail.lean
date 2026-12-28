import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
/-!
# The high-degree part of a graded series bounded on a disk

A family `e z` graded by a degree, whose generating function `F t = ∑ e z t ^ deg z` converges absolutely and is
bounded by `B` on the disk `‖t‖ < R` with `R > 1`, has its part of degree at least `J` bounded by
`B ρ / (ρ - 1) · ρ^{-J}` for every `1 < ρ < R` (Cauchy estimates on the circle of radius `ρ`).
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. Put `F_d := ∑' z, if deg z = d then e z else 0` (summable at `t = 1`). For `‖t‖ < R` the family
`z ↦ e z t ^ deg z` is absolutely summable, so it can be summed fibrewise over the degree
(`HasSum.sigma` after `Equiv.sigmaFiberEquiv deg`, or `HasSum.tsum_fiberwise`): `HasSum (fun d => F_d * t ^ d) (F t)`,
with `∑ ‖F_d‖ ‖t‖^d < ∞`. Hence `F` agrees on `ball 0 R` with the power series `∑ F_d t^d`, which is
`DifferentiableOn ℂ` there (e.g. `FormalMultilinearSeries.ofScalars ℂ F_d` has radius `≥ R`, or termwise via
`differentiableOn_tsum_of_summable_norm`), and `iteratedDeriv d F 0 = d! F_d` (`HasFPowerSeriesAt` coefficients, or
`Complex.hasSum_taylorSeries_on_ball` with uniqueness of power series coefficients `HasFPowerSeriesAt.eq_formalMultilinearSeries`).
The Cauchy estimate `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` on the sphere of radius `ρ` gives
`‖F_d‖ ≤ B ρ^{-d}`. Finally `∑' z, (if J ≤ deg z then e z else 0) = ∑' d, (if J ≤ d then F_d else 0)` (fibrewise at
`t = 1`) and `∑_{d ≥ J} B ρ^{-d} = B ρ^{-J} / (1 - ρ⁻¹) = B ρ / (ρ - 1) · ρ^{-J}` (`tsum_geometric_of_lt_one`). -/
/-- The part of degree at least `J` of an absolutely convergent graded series whose generating function is bounded by
`B` on the disk of radius `R > 1` is at most `B ρ / (ρ - 1) · ρ^{-J}` for every `1 < ρ < R`. -/
theorem graded_tail_norm_le {Z : Type*} (deg : Z → ℕ) (e : Z → ℂ) (F : ℂ → ℂ) {R B ρ : ℝ}
    (hρ : 1 < ρ) (hρR : ρ < R)
    (hsum : ∀ t : ℂ, ‖t‖ < R → Summable fun z => ‖e z‖ * ‖t‖ ^ deg z)
    (hF : ∀ t : ℂ, ‖t‖ < R → HasSum (fun z => e z * t ^ deg z) (F t))
    (hB : ∀ t : ℂ, ‖t‖ < R → ‖F t‖ ≤ B) (J : ℕ) :
    ‖∑' z, (if J ≤ deg z then e z else 0)‖ ≤ B * (ρ / (ρ - 1)) * ρ⁻¹ ^ J := by
  classical
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have h1R : (1 : ℝ) < R := by linarith
  have hR0 : (0 : ℝ) < R := by linarith
  have hB0 : 0 ≤ B := by
    have h := hB 0 (by simpa using hR0)
    exact le_trans (norm_nonneg _) h
  -- The coefficient of degree `d` of the power series of `F` at `0`.
  set c : ℕ → ℂ := fun d => ∑' z : deg ⁻¹' ({d} : Set ℕ), e z with hc
  have habs1 : Summable fun z : Z => ‖e z‖ := by
    have h := hsum 1 (by simpa using h1R)
    simpa using h
  -- Fibrewise summation: `F t = ∑' d, c d * t ^ d` for `‖t‖ < R`.
  have hfib : ∀ t : ℂ, ‖t‖ < R → HasSum (fun d => c d * t ^ d) (F t) := by
    intro t ht
    have h := (hF t ht).tsum_fiberwise deg
    have hdeq : ∀ d : ℕ,
        (∑' z : deg ⁻¹' ({d} : Set ℕ), e (z : Z) * t ^ deg (z : Z)) = c d * t ^ d := by
      intro d
      have h1 : ∀ z : ↥(deg ⁻¹' ({d} : Set ℕ)),
          e (z : Z) * t ^ deg (z : Z) = e (z : Z) * t ^ d :=
        fun z => by rw [show deg (z : Z) = d from z.2]
      rw [tsum_congr h1, tsum_mul_right]
    simpa only [hdeq] using h
  -- Absolute summability of the coefficients at radius `r < R`.
  have hcs : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun d : ℕ => ‖c d‖ * r ^ d := by
    intro r hr0 hrR
    have habs : Summable fun z : Z => ‖e z‖ * r ^ deg z := by
      have h := hsum (r : ℂ)
        (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] using hrR)
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] using h
    have hfibabs : HasSum (fun d : ℕ => ∑' z : deg ⁻¹' ({d} : Set ℕ), ‖e (z : Z)‖ * r ^ deg (z : Z))
        (∑' z : Z, ‖e z‖ * r ^ deg z) := habs.hasSum.tsum_fiberwise deg
    refine Summable.of_nonneg_of_le (fun d => by positivity) (fun d => ?_) hfibabs.summable
    have hfiber : Summable fun z : ↥(deg ⁻¹' ({d} : Set ℕ)) => ‖e (z : Z)‖ :=
      habs1.subtype (fun z => deg z ∈ ({d} : Set ℕ))
    calc ‖c d‖ * r ^ d
        = ‖∑' z : ↥(deg ⁻¹' ({d} : Set ℕ)), e (z : Z)‖ * r ^ d := by rw [hc]
      _ ≤ (∑' z : ↥(deg ⁻¹' ({d} : Set ℕ)), ‖e (z : Z)‖) * r ^ d := by
            exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hfiber) (by positivity)
      _ = ∑' z : ↥(deg ⁻¹' ({d} : Set ℕ)), ‖e (z : Z)‖ * r ^ d := by rw [tsum_mul_right]
      _ = ∑' z : ↥(deg ⁻¹' ({d} : Set ℕ)), ‖e (z : Z)‖ * r ^ deg (z : Z) := by
            apply tsum_congr
            intro z
            rw [show deg (z : Z) = d from z.2]
  -- A radius between `ρ` and `R` for the power series expansion of `F`.
  set R' : ℝ := (ρ + R) / 2 with hR'
  have hρR' : ρ < R' := by rw [hR']; linarith
  have hR'R : R' < R := by rw [hR']; linarith
  have hR'0 : 0 < R' := by linarith
  have hmem : ∀ y : ℂ, edist y (0 : ℂ) = ENNReal.ofReal ‖y‖ := by
    intro y
    rw [edist_dist, Complex.dist_eq]
    simp
  have hrad : ENNReal.ofReal R' ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    have hs : Summable fun n : ℕ =>
        ‖FormalMultilinearSeries.ofScalars ℂ c n‖ * ((⟨R', hR'0.le⟩ : NNReal) : ℝ) ^ n := by
      simpa [FormalMultilinearSeries.ofScalars_norm] using hcs R' hR'0.le hR'R
    have h := FormalMultilinearSeries.le_radius_of_summable_norm
      (p := (FormalMultilinearSeries.ofScalars ℂ c)) hs
    rw [ENNReal.ofReal_eq_coe_nnreal hR'0.le]
    exact h
  have hps : HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars ℂ c) 0 (ENNReal.ofReal R') := by
    refine ⟨hrad, ENNReal.ofReal_pos.mpr hR'0, ?_⟩
    intro y hy
    have hy' : ‖y‖ < R' := by
      rw [Metric.mem_eball, hmem, ENNReal.ofReal_lt_ofReal_iff hR'0] at hy
      exact hy
    have hyR : ‖y‖ < R := by linarith
    have h := hfib y hyR
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h
  have hdiff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) ρ) := by
    refine hps.differentiableOn.mono ?_
    intro y hy
    rw [Metric.mem_ball, Complex.dist_eq] at hy
    simp only [sub_zero] at hy
    rw [Metric.mem_eball, hmem, ENNReal.ofReal_lt_ofReal_iff hR'0]
    linarith
  have hcont : ContinuousOn F (Metric.closedBall (0 : ℂ) ρ) := by
    refine hps.continuousOn.mono ?_
    intro y hy
    rw [Metric.mem_closedBall, Complex.dist_eq] at hy
    simp only [sub_zero] at hy
    rw [Metric.mem_eball, hmem, ENNReal.ofReal_lt_ofReal_iff hR'0]
    linarith
  have hdc : DiffContOnCl ℂ F (Metric.ball (0 : ℂ) ρ) :=
    ⟨hdiff, hcont.mono Metric.closure_ball_subset_closedBall⟩
  -- Cauchy's estimate on the circle of radius `ρ`.
  have hcauchy : ∀ d : ℕ, ‖iteratedDeriv d F 0‖ ≤ (d.factorial : ℝ) * B / ρ ^ d := by
    intro d
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le d hρ0 hdc ?_
    intro z hz
    have hz' : ‖z‖ = ρ := by
      rw [Metric.mem_sphere, Complex.dist_eq] at hz
      simpa using hz
    exact hB z (by rw [hz']; exact hρR)
  -- The coefficients are bounded by `B ρ⁻ᵈ`.
  have hcoef : ∀ d : ℕ, ‖c d‖ ≤ B * ρ⁻¹ ^ d := by
    intro d
    have hfac : (d.factorial : ℂ) * c d = iteratedDeriv d F 0 := by
      have h := hps.factorial_smul (y := (1 : ℂ)) d
      rw [iteratedDeriv_eq_iteratedFDeriv]
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, nsmul_eq_mul, mul_comm] using h
    have hnorm : (d.factorial : ℝ) * ‖c d‖ = ‖iteratedDeriv d F 0‖ := by
      rw [← hfac, norm_mul]
      simp
    have hfacpos : (0 : ℝ) < (d.factorial : ℝ) := by positivity
    have hb := hcauchy d
    rw [← hnorm, mul_div_assoc] at hb
    have hle : ‖c d‖ ≤ B / ρ ^ d := le_of_mul_le_mul_left hb hfacpos
    calc ‖c d‖ ≤ B / ρ ^ d := hle
      _ = B * ρ⁻¹ ^ d := by rw [div_eq_mul_inv, inv_pow]
  have hsumc : Summable fun d : ℕ => c d := by
    refine Summable.of_norm_bounded (g := fun d : ℕ => ‖c d‖ * ρ ^ d) (hcs ρ hρ0.le hρR) ?_
    intro d
    have h1 : (1 : ℝ) ≤ ρ ^ d := one_le_pow₀ hρ.le
    calc ‖c d‖ = ‖c d‖ * 1 := by ring
      _ ≤ ‖c d‖ * ρ ^ d := by gcongr
  have hStail : Summable fun z : Z => (if J ≤ deg z then e z else 0) := by
    refine Summable.of_norm_bounded (g := fun z : Z => ‖e z‖) habs1 ?_
    intro z
    by_cases hz : J ≤ deg z <;> simp [hz]
  -- Summing fibrewise at `t = 1`.
  have htail : (∑' z : Z, (if J ≤ deg z then e z else 0))
      = ∑' d : ℕ, (if J ≤ d then c d else 0) := by
    have h := hStail.hasSum.tsum_fiberwise deg
    rw [← h.tsum_eq]
    apply tsum_congr
    intro d
    have h1 : ∀ z : ↥(deg ⁻¹' ({d} : Set ℕ)),
        (if J ≤ deg (z : Z) then e (z : Z) else 0) = (if J ≤ d then e (z : Z) else 0) :=
      fun z => by rw [show deg (z : Z) = d from z.2]
    rw [tsum_congr h1]
    by_cases hJ : J ≤ d
    · simp only [hJ, ite_true]
      rw [hc]
    · simp only [hJ, ite_false]
      simp
  rw [htail]
  have hbound : ‖∑' d : ℕ, (if J ≤ d then c d else 0)‖
      ≤ ∑' d : ℕ, (if J ≤ d then B * ρ⁻¹ ^ d else 0) := by
    have hs1 : Summable fun d : ℕ => ‖(if J ≤ d then c d else 0)‖ := by
      refine Summable.of_nonneg_of_le (fun d => by positivity) (fun d => ?_) hsumc.norm
      by_cases hJ : J ≤ d <;> simp [hJ]
    have hs2 : Summable fun d : ℕ => (if J ≤ d then B * ρ⁻¹ ^ d else 0) := by
      have hx1 : ρ⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]
        exact Or.inr hρ
      have hgeo : Summable fun d : ℕ => B * ρ⁻¹ ^ d :=
        (summable_geometric_of_lt_one (by positivity) hx1).mul_left B
      refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hgeo
      · by_cases hJ : J ≤ d
        · simp only [hJ, ite_true]
          exact mul_nonneg hB0 (by positivity)
        · simp [hJ]
      · by_cases hJ : J ≤ d
        · simp [hJ]
        · simp only [hJ, ite_false]
          exact mul_nonneg hB0 (by positivity)
    refine (norm_tsum_le_tsum_norm hs1).trans ?_
    refine Summable.tsum_mono hs1 hs2 ?_
    intro d
    by_cases hJ : J ≤ d
    · simpa [hJ] using hcoef d
    · simp [hJ]
  -- The geometric tail.
  have hgeom : ∀ J : ℕ, (∑' d : ℕ, (if J ≤ d then (ρ⁻¹ : ℝ) ^ d else 0))
      = ρ⁻¹ ^ J * (1 - ρ⁻¹)⁻¹ := by
    intro J
    have hx0 : (0 : ℝ) ≤ ρ⁻¹ := by positivity
    have hx1 : ρ⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      exact Or.inr hρ
    have hA : Summable fun d : ℕ => ite (J ≤ d) ((ρ⁻¹ : ℝ) ^ d) 0 := by
      have hgeo : Summable fun d : ℕ => (ρ⁻¹ : ℝ) ^ d := summable_geometric_of_lt_one hx0 hx1
      refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hgeo
      · by_cases hJ : J ≤ d
        · simp only [hJ, ite_true]; positivity
        · simp [hJ]
      · by_cases hJ : J ≤ d
        · simp [hJ]
        · simp only [hJ, ite_false]; positivity
    have hB0 : ((Finset.range J).sum fun d : ℕ => ite (J ≤ d) ((ρ⁻¹ : ℝ) ^ d) 0) = 0 :=
      Finset.sum_eq_zero fun d hd => by
        simp [not_le.2 (Finset.mem_range.1 hd)]
    simp [-inv_pow, ← Summable.sum_add_tsum_nat_add J hA, hB0, pow_add, tsum_mul_right,
      tsum_geometric_of_lt_one hx0 hx1] <;> ring
  calc ‖∑' d : ℕ, (if J ≤ d then c d else 0)‖
      ≤ ∑' d : ℕ, (if J ≤ d then B * ρ⁻¹ ^ d else 0) := hbound
    _ = B * ∑' d : ℕ, (if J ≤ d then ρ⁻¹ ^ d else 0) := by
          rw [← tsum_mul_left]
          apply tsum_congr
          intro d
          by_cases hJ : J ≤ d <;> simp [hJ]
    _ = B * (ρ⁻¹ ^ J * (1 - ρ⁻¹)⁻¹) := by rw [hgeom J]
    _ = B * (ρ / (ρ - 1)) * ρ⁻¹ ^ J := by
          have h1 : (1 : ℝ) - ρ⁻¹ = (ρ - 1) / ρ := by
            field_simp
          rw [h1, inv_div]
          ring

end Hilbert16.MixedLayers
