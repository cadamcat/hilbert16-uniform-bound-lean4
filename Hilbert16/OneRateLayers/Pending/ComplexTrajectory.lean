import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.Pending.AnalyticVolterra
/-!
# Holomorphic solutions in complex slow time
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set MeasureTheory Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `layerTimeRoom r` is open (union of balls) and star-shaped about `0` (`σ • z` stays within `σ r ≤ r` of `σ t`). Parameters `z ∈ P := layerTimeRoom r` (with `P = ℂ`); integrand `Gz σ y = z * G (σ * z) y` on `Ω = Metric.ball z₀ R₀`; `‖z‖ ≤ 1 + r`, so `‖Gz‖ ≤ (1 + r) * M` and Lipschitz `(1 + r) * L ≤ 1 / 2`. Apply `exists_analytic_volterra` with `y₀ = fun _ => u₀`, `ρ` any positive number with `ρ₀ + ρ < R₀` and `(1 + r) * M ≤ ρ` (closed balls about `u₀` of radius `ρ` lie in `Ω`). Let `U z = u z 1`, analytic on `P`. Scaling: `u z τ = U (τ * z)` for `τ ∈ [0,1]` (both solve the Volterra equation of parameter `τ * z` after `intervalIntegral.integral_comp_mul_left`; uniqueness by the contraction estimate, Lipschitz mass `≤ 1/2`). For `z ≠ 0`: `τ ↦ u z τ` has derivative `z * G (τ z) (u z τ)` (FTC, continuity) and `τ ↦ U (τ z)` has derivative `deriv U (τ z) * z`; at `τ = 1` cancel `z`. At `z = 0`: `deriv U` and `s ↦ G s (U s)` are continuous and agree on a punctured neighborhood, so they agree at `0`. `U 0 = u₀` (the solution of the zero integrand). Bound: `‖U s - z₀‖ ≤ ‖U s - u₀‖ + ‖u₀ - z₀‖ ≤ ρ + ρ₀ < R₀`. -/

/-- The complex slow-time room is open. -/
private lemma layerTimeRoom_isOpen (r : ℝ) : IsOpen (layerTimeRoom r) := by
  have h : layerTimeRoom r = ⋃ t ∈ Icc (0 : ℝ) 1, Metric.ball (t : ℂ) r := by
    ext s
    simp [layerTimeRoom, Metric.mem_ball, dist_eq_norm]
  rw [h]
  exact isOpen_iUnion fun t => isOpen_iUnion fun _ => Metric.isOpen_ball

/-- The complex slow-time room is star-shaped about the origin. -/
private lemma layerTimeRoom_star {r : ℝ} {z : ℂ} (hz : z ∈ layerTimeRoom r)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) : (σ : ℂ) * z ∈ layerTimeRoom r := by
  simp only [layerTimeRoom] at hz ⊢
  obtain ⟨t, ht, hzt⟩ := hz
  refine ⟨σ * t, ⟨mul_nonneg hσ.1 ht.1, by nlinarith [hσ.1, hσ.2, ht.1, ht.2]⟩, ?_⟩
  have h1 : (σ : ℂ) * z - ((σ * t : ℝ) : ℂ) = (σ : ℂ) * (z - (t : ℂ)) := by
    push_cast
    ring
  rw [h1, norm_mul]
  have hσn : ‖(σ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hσ.1], hσ.2⟩
  calc ‖(σ : ℂ)‖ * ‖z - (t : ℂ)‖ ≤ 1 * ‖z - (t : ℂ)‖ :=
        mul_le_mul_of_nonneg_right hσn (norm_nonneg _)
    _ = ‖z - (t : ℂ)‖ := one_mul _
    _ < r := hzt

/-- Points of the complex slow-time room have norm at most `1 + r`. -/
private lemma layerTimeRoom_norm_le {r : ℝ} (_hr : 0 < r) {z : ℂ} (hz : z ∈ layerTimeRoom r) :
    ‖z‖ ≤ 1 + r := by
  simp only [layerTimeRoom] at hz
  obtain ⟨t, ht, hzt⟩ := hz
  have h1 : ‖z‖ ≤ ‖z - (t : ℂ)‖ + ‖(t : ℂ)‖ := by
    have := norm_add_le (z - (t : ℂ)) (t : ℂ)
    simpa using this
  have h2 : ‖(t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  linarith

private lemma layerTimeRoom_zero {r : ℝ} (hr : 0 < r) : (0 : ℂ) ∈ layerTimeRoom r := by
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  simpa using hr

private lemma layerTimeRoom_one {r : ℝ} (hr : 0 < r) : (1 : ℂ) ∈ layerTimeRoom r := by
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  simpa using hr

/-- Uniqueness for solutions of a Lipschitz Volterra integral equation on the unit interval,
with total Lipschitz mass at most `1 / 2`. -/
private theorem volterra_eq_of_continuousOn {Ω : Set ℂ} {F : ℝ → ℂ → ℂ} {L : ℝ} {y₀ : ℂ}
    {u v : ℝ → ℂ}
    (hFc : ContinuousOn (fun x : ℝ × ℂ => F x.1 x.2) (Icc (0 : ℝ) 1 ×ˢ Ω))
    (hL : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, ∀ y' ∈ Ω, ‖F σ y - F σ y'‖ ≤ L * ‖y - y'‖)
    (hL12 : L ≤ 1 / 2)
    (hu : ContinuousOn u (Icc (0 : ℝ) 1)) (hv : ContinuousOn v (Icc (0 : ℝ) 1))
    (huΩ : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Ω) (hvΩ : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ Ω)
    (hue : ∀ t ∈ Icc (0 : ℝ) 1, u t = y₀ + ∫ σ in (0 : ℝ)..t, F σ (u σ))
    (hve : ∀ t ∈ Icc (0 : ℝ) 1, v t = y₀ + ∫ σ in (0 : ℝ)..t, F σ (v σ)) :
    ∀ t ∈ Icc (0 : ℝ) 1, u t = v t := by
  have hL'12 : max L 0 ≤ 1 / 2 := max_le hL12 (by norm_num)
  have hL'0 : (0 : ℝ) ≤ max L 0 := le_max_right _ _
  have hFuc : ContinuousOn (fun σ => F σ (u σ)) (Icc (0 : ℝ) 1) :=
    hFc.comp (continuousOn_id.prodMk hu) fun σ hσ => ⟨⟨hσ.1, hσ.2⟩, huΩ σ ⟨hσ.1, hσ.2⟩⟩
  have hFvc : ContinuousOn (fun σ => F σ (v σ)) (Icc (0 : ℝ) 1) :=
    hFc.comp (continuousOn_id.prodMk hv) fun σ hσ => ⟨⟨hσ.1, hσ.2⟩, hvΩ σ ⟨hσ.1, hσ.2⟩⟩
  have hdc : ContinuousOn (fun t => ‖u t - v t‖) (Icc (0 : ℝ) 1) := (hu.sub hv).norm
  obtain ⟨t₀, ht₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hdc
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t - v t‖ ≤ max L 0 * ‖u t₀ - v t₀‖ := by
    intro t ht
    have huI : IntervalIntegrable (fun σ => F σ (u σ)) volume 0 t :=
      (hFuc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hvI : IntervalIntegrable (fun σ => F σ (v σ)) volume 0 t :=
      (hFvc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hsub : u t - v t = ∫ σ in (0 : ℝ)..t, (F σ (u σ) - F σ (v σ)) := by
      rw [hue t ht, hve t ht, intervalIntegral.integral_sub huI hvI]
      ring
    have hInt1 : IntervalIntegrable (fun σ => ‖F σ (u σ) - F σ (v σ)‖) volume 0 t :=
      ((hFuc.sub hFvc).mono (Icc_subset_Icc le_rfl ht.2)).norm.intervalIntegrable_of_Icc ht.1
    have hInt2 : IntervalIntegrable (fun σ => max L 0 * ‖u σ - v σ‖) volume 0 t :=
      ((hdc.mono (Icc_subset_Icc le_rfl ht.2)).const_mul (max L 0)).intervalIntegrable_of_Icc ht.1
    have hInt3 : IntervalIntegrable (fun σ => max L 0 * ‖u t₀ - v t₀‖) volume 0 t :=
      intervalIntegrable_const
    calc ‖u t - v t‖ = ‖∫ σ in (0 : ℝ)..t, (F σ (u σ) - F σ (v σ))‖ := by rw [hsub]
      _ ≤ ∫ σ in (0 : ℝ)..t, ‖F σ (u σ) - F σ (v σ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ σ in (0 : ℝ)..t, max L 0 * ‖u σ - v σ‖ := by
            apply intervalIntegral.integral_mono_on ht.1 hInt1 hInt2
            intro σ hσ
            have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans ht.2⟩
            calc ‖F σ (u σ) - F σ (v σ)‖ ≤ L * ‖u σ - v σ‖ :=
                  hL σ hσ1 (u σ) (huΩ σ hσ1) (v σ) (hvΩ σ hσ1)
              _ ≤ max L 0 * ‖u σ - v σ‖ :=
                  mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)
      _ ≤ ∫ σ in (0 : ℝ)..t, max L 0 * ‖u t₀ - v t₀‖ := by
            apply intervalIntegral.integral_mono_on ht.1 hInt2 hInt3
            intro σ hσ
            exact mul_le_mul_of_nonneg_left (hmax ⟨hσ.1, hσ.2.trans ht.2⟩) hL'0
      _ = max L 0 * ‖u t₀ - v t₀‖ * t := by
            rw [intervalIntegral.integral_const]
            simp only [sub_zero, smul_eq_mul]
            ring
      _ ≤ max L 0 * ‖u t₀ - v t₀‖ := by
            have hD : (0 : ℝ) ≤ ‖u t₀ - v t₀‖ := norm_nonneg _
            have h1 := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hL'0 hD)
            simpa using h1
  have hD := key t₀ ht₀
  have hD0 : (0 : ℝ) ≤ ‖u t₀ - v t₀‖ := norm_nonneg _
  have hDzero : ‖u t₀ - v t₀‖ = 0 := by
    have hle : ‖u t₀ - v t₀‖ ≤ 1 / 2 * ‖u t₀ - v t₀‖ :=
      le_trans hD (mul_le_mul_of_nonneg_right hL'12 hD0)
    linarith
  intro t ht
  have h := key t ht
  rw [hDzero, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- A holomorphic equation in complex slow time with small integrated size and Lipschitz constant on the slow-time room has a holomorphic solution on the whole room that stays in the state ball. -/
theorem exists_complex_trajectory {r R₀ M L ρ₀ : ℝ} (hr : 0 < r) {z₀ u₀ : ℂ}
    {G : ℂ → ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => G x.1 x.2) (layerTimeRoom r ×ˢ Metric.ball z₀ R₀))
    (hM : ∀ s ∈ layerTimeRoom r, ∀ y ∈ Metric.ball z₀ R₀, ‖G s y‖ ≤ M)
    (hL : ∀ s ∈ layerTimeRoom r, ∀ y ∈ Metric.ball z₀ R₀, ∀ y' ∈ Metric.ball z₀ R₀,
      ‖G s y - G s y'‖ ≤ L * ‖y - y'‖)
    (hM0 : 0 ≤ M) (hu₀ : ‖u₀ - z₀‖ ≤ ρ₀) (hMr : ρ₀ + (1 + r) * M < R₀) (hLr : (1 + r) * L ≤ 1 / 2) :
    ∃ U : ℂ → ℂ, U 0 = u₀ ∧ ∀ s ∈ layerTimeRoom r,
      HasDerivAt U (G s (U s)) s ∧ ‖U s - z₀‖ < R₀ := by
  have hPopen : IsOpen (layerTimeRoom r) := layerTimeRoom_isOpen r
  have hP0 : (0 : ℂ) ∈ layerTimeRoom r := layerTimeRoom_zero hr
  have hP1 : (1 : ℂ) ∈ layerTimeRoom r := layerTimeRoom_one hr
  -- the size of the state variation
  set ρ : ℝ := ((1 + r) * M + (R₀ - ρ₀)) / 2 with hρdef
  have hMge : (0 : ℝ) ≤ (1 + r) * M := by nlinarith
  have hρM : (1 + r) * M < ρ := by rw [hρdef]; linarith
  have hρpos : 0 < ρ := lt_of_le_of_lt hMge hρM
  have hρR : ρ + ρ₀ < R₀ := by rw [hρdef]; linarith
  -- a nonnegative form of the Lipschitz constant
  have hLip0 : ∀ s ∈ layerTimeRoom r, ∀ y ∈ Metric.ball z₀ R₀, ∀ y' ∈ Metric.ball z₀ R₀,
      ‖G s y - G s y'‖ ≤ max L 0 * ‖y - y'‖ := by
    intro s hs y hy y' hy'
    exact le_trans (hL s hs y hy y' hy')
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  have hLip12 : (1 + r) * max L 0 ≤ 1 / 2 := by
    rcases le_total 0 L with hL0 | hL0
    · rwa [max_eq_left hL0]
    · rw [max_eq_right hL0, mul_zero]
      norm_num
  have hGa : ∀ σ ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ
      (fun x : ℂ × ℂ => x.1 * G (σ * x.1) x.2) (layerTimeRoom r ×ˢ Metric.ball z₀ R₀) := by
    intro σ hσ
    have hmap : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => ((σ : ℂ) * x.1, x.2))
        (layerTimeRoom r ×ˢ Metric.ball z₀ R₀) :=
      (analyticOnNhd_const.mul analyticOnNhd_fst).prod analyticOnNhd_snd
    have hmaps : MapsTo (fun x : ℂ × ℂ => ((σ : ℂ) * x.1, x.2))
        (layerTimeRoom r ×ˢ Metric.ball z₀ R₀) (layerTimeRoom r ×ˢ Metric.ball z₀ R₀) :=
      fun x hx => ⟨layerTimeRoom_star hx.1 hσ, hx.2⟩
    have hcomp := hG.comp hmap hmaps
    simpa using analyticOnNhd_fst.mul hcomp
  have hGc : ContinuousOn (fun x : ℂ × ℝ × ℂ => x.1 * G (x.2.1 * x.1) x.2.2)
      (layerTimeRoom r ×ˢ (Icc (0 : ℝ) 1 ×ˢ Metric.ball z₀ R₀)) := by
    have hmapc : ContinuousOn (fun x : ℂ × ℝ × ℂ => ((x.2.1 : ℂ) * x.1, x.2.2))
        (layerTimeRoom r ×ˢ (Icc (0 : ℝ) 1 ×ˢ Metric.ball z₀ R₀)) := by
      apply ContinuousOn.prodMk
      · exact ((Complex.continuous_ofReal.comp continuous_snd.fst).mul continuous_fst).continuousOn
      · exact continuous_snd.snd.continuousOn
    have hmaps : MapsTo (fun x : ℂ × ℝ × ℂ => ((x.2.1 : ℂ) * x.1, x.2.2))
        (layerTimeRoom r ×ˢ (Icc (0 : ℝ) 1 ×ˢ Metric.ball z₀ R₀))
        (layerTimeRoom r ×ˢ Metric.ball z₀ R₀) := by
      rintro ⟨p, σ, y⟩ ⟨hp, hσ, hy⟩
      exact ⟨layerTimeRoom_star hp hσ, hy⟩
    exact continuous_fst.continuousOn.mul (hG.continuousOn.comp hmapc hmaps)
  have hball : ∀ p ∈ layerTimeRoom r, Metric.closedBall u₀ ρ ⊆ Metric.ball z₀ R₀ := by
    intro p hp z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖z - z₀‖ ≤ ‖z - u₀‖ + ‖u₀ - z₀‖ := norm_sub_le_norm_sub_add_norm_sub z u₀ z₀
    linarith
  have hMvol : ∀ p ∈ layerTimeRoom r, ∀ σ ∈ Icc (0 : ℝ) 1,
      ∀ y ∈ Metric.ball z₀ R₀, ‖p * G (σ * p) y‖ ≤ (1 + r) * M := by
    intro p hp σ hσ y hy
    rw [norm_mul]
    exact mul_le_mul (layerTimeRoom_norm_le hr hp)
      (hM (σ * p) (layerTimeRoom_star hp hσ) y hy) (norm_nonneg _) (by linarith)
  have hLvol : ∀ p ∈ layerTimeRoom r, ∀ σ ∈ Icc (0 : ℝ) 1,
      ∀ y ∈ Metric.ball z₀ R₀, ∀ y' ∈ Metric.ball z₀ R₀,
      ‖p * G (σ * p) y - p * G (σ * p) y'‖ ≤ (1 + r) * max L 0 * ‖y - y'‖ := by
    intro p hp σ hσ y hy y' hy'
    rw [← mul_sub, norm_mul]
    calc ‖p‖ * ‖G (σ * p) y - G (σ * p) y'‖
        ≤ (1 + r) * (max L 0 * ‖y - y'‖) :=
          mul_le_mul (layerTimeRoom_norm_le hr hp)
            (hLip0 (σ * p) (layerTimeRoom_star hp hσ) y hy y' hy')
            (norm_nonneg _) (by linarith)
      _ = (1 + r) * max L 0 * ‖y - y'‖ := by ring
  have hMi : ∀ p ∈ layerTimeRoom r,
      IntervalIntegrable (fun _ : ℝ => (1 + r) * M) volume 0 1 ∧
        ∫ σ in (0 : ℝ)..1, ((1 + r) * M) ≤ ρ := by
    intro p hp
    refine ⟨intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    linarith
  have hLi : ∀ p ∈ layerTimeRoom r,
      IntervalIntegrable (fun _ : ℝ => (1 + r) * max L 0) volume 0 1 ∧
        ∫ σ in (0 : ℝ)..1, ((1 + r) * max L 0) ≤ 1 / 2 := by
    intro p hp
    refine ⟨intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul]
    exact hLip12
  obtain ⟨u, huan, hucont, hueq, _⟩ :=
    exists_analytic_volterra (P := ℂ) (U := layerTimeRoom r) (Ω := Metric.ball z₀ R₀)
      (y₀ := fun _ : ℂ => u₀) hPopen Metric.isOpen_ball analyticOnNhd_const
      (G := fun p σ y => p * G (σ * p) y) hGa hGc hρpos hball
      (M := fun _ _ => (1 + r) * M) (L := fun _ _ => (1 + r) * max L 0)
      hMvol hLvol hMi hLi
  -- the holomorphic trajectory is the value of the solution at time one
  set V : ℂ → ℂ := fun p => u p 1 with hV
  have hVana : AnalyticOnNhd ℂ V (layerTimeRoom r) := by
    rw [hV]
    exact huan 1 ⟨zero_le_one, le_rfl⟩
  have hV0 : V 0 = u₀ := by
    rw [hV]
    have h : u 0 1 = u₀ + ∫ σ in (0 : ℝ)..1, (0 : ℂ) * G (σ * 0) (u 0 σ) :=
      (hueq 0 hP0 1 ⟨zero_le_one, le_rfl⟩).2
    have hz : (∫ σ in (0 : ℝ)..1, (0 : ℂ) * G (σ * 0) (u 0 σ)) = 0 := by simp
    simpa [hz] using h
  -- the solution stays in the state ball
  have hu_ball : ∀ p ∈ layerTimeRoom r, ∀ τ ∈ Icc (0 : ℝ) 1, u p τ ∈ Metric.ball z₀ R₀ := by
    intro p hp τ hτ
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := (hueq p hp τ hτ).1
    have h2 : ‖u p τ - z₀‖ ≤ ‖u p τ - u₀‖ + ‖u₀ - z₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub (u p τ) u₀ z₀
    linarith
  -- the solution is continuous on the unit interval
  have hu_cont : ∀ p ∈ layerTimeRoom r, ContinuousOn (fun τ : ℝ => u p τ) (Icc (0 : ℝ) 1) := by
    intro p hp
    exact hucont.comp (continuous_const.prodMk continuous_id).continuousOn (fun τ hτ => ⟨hp, hτ⟩)
  -- the scaling law: the solution at parameter `p` and time `τ` is the trajectory at `τ * p`
  have hu_scale : ∀ p ∈ layerTimeRoom r, ∀ τ ∈ Icc (0 : ℝ) 1,
      u p τ = V ((τ : ℂ) * p) := by
    intro p hp τ hτ
    rcases eq_or_lt_of_le hτ.1 with hτ0 | hτ0
    · subst hτ0
      have h1 : u p 0 = u₀ := by
        simpa using (hueq p hp 0 ⟨le_rfl, zero_le_one⟩).2
      have h2 : V (((0 : ℝ) : ℂ) * p) = u₀ := by
        simp only [Complex.ofReal_zero, zero_mul]
        exact hV0
      rw [h1, h2]
    · -- positive time: compare two solutions of the equation at parameter `τ * p`
      set q : ℂ := (τ : ℂ) * p with hq
      have hqP : q ∈ layerTimeRoom r := layerTimeRoom_star hp ⟨hτ0.le, hτ.2⟩
      have ha : ContinuousOn (fun σ : ℝ => u p (τ * σ)) (Icc (0 : ℝ) 1) :=
        (hu_cont p hp).comp (continuous_const.mul continuous_id).continuousOn
          (fun σ hσ => ⟨mul_nonneg hτ0.le hσ.1, by nlinarith [hτ.2, hσ.2]⟩)
      have hb : ContinuousOn (fun σ : ℝ => u q σ) (Icc (0 : ℝ) 1) := hu_cont q hqP
      have haΩ : ∀ t ∈ Icc (0 : ℝ) 1, (fun σ : ℝ => u p (τ * σ)) t ∈ Metric.ball z₀ R₀ := by
        intro t ht
        exact hu_ball p hp (τ * t) ⟨mul_nonneg hτ0.le ht.1, by nlinarith [hτ.2, ht.2]⟩
      have hbΩ : ∀ t ∈ Icc (0 : ℝ) 1, (fun σ : ℝ => u q σ) t ∈ Metric.ball z₀ R₀ := by
        intro t ht
        exact hu_ball q hqP t ht
      have hae : ∀ t ∈ Icc (0 : ℝ) 1, (fun σ : ℝ => u p (τ * σ)) t =
          u₀ + ∫ σ in (0 : ℝ)..t, q * G (σ * q) ((fun σ : ℝ => u p (τ * σ)) σ) := by
        intro t ht
        have ht' : τ * t ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hτ0.le ht.1, by nlinarith [hτ.2, ht.2]⟩
        have hbase : u p (τ * t) = u₀ + ∫ s in (0 : ℝ)..(τ * t), p * G (s * p) (u p s) :=
          (hueq p hp (τ * t) ht').2
        have hsmul : (∫ s in (0 : ℝ)..(τ * t), p * G (s * p) (u p s))
            = (τ : ℂ) * ∫ x in (0 : ℝ)..t, p * G ((τ * x : ℝ) * p) (u p (τ * x)) := by
          have h := intervalIntegral.smul_integral_comp_mul_left
            (a := (0 : ℝ)) (b := t) (f := fun s : ℝ => p * G (s * p) (u p s)) τ
          simpa [Complex.real_smul, mul_zero] using h.symm
        calc u p (τ * t) = u₀ + ∫ s in (0 : ℝ)..(τ * t), p * G (s * p) (u p s) := hbase
          _ = u₀ + (τ : ℂ) * ∫ x in (0 : ℝ)..t,
                p * G ((τ * x : ℝ) * p) (u p (τ * x)) := by rw [hsmul]
          _ = u₀ + ∫ x in (0 : ℝ)..t,
                (τ : ℂ) * (p * G ((τ * x : ℝ) * p) (u p (τ * x))) := by
                rw [← intervalIntegral.integral_const_mul]
          _ = u₀ + ∫ x in (0 : ℝ)..t, q * G (x * q) (u p (τ * x)) := by
                congr 1
                apply intervalIntegral.integral_congr
                intro x _
                simp only
                have hx1 : ((τ * x : ℝ) : ℂ) * p = (x : ℂ) * q := by
                  rw [hq]
                  push_cast
                  ring
                rw [hx1]
                have h2 : (τ : ℂ) * (p * G ((x : ℂ) * q) (u p (τ * x)))
                    = ((τ : ℂ) * p) * G ((x : ℂ) * q) (u p (τ * x)) := by ring
                rw [h2, ← hq]
      have hbe : ∀ t ∈ Icc (0 : ℝ) 1, (fun σ : ℝ => u q σ) t =
          u₀ + ∫ σ in (0 : ℝ)..t, q * G (σ * q) ((fun σ : ℝ => u q σ) σ) := by
        intro t ht
        exact (hueq q hqP t ht).2
      have hFc : ContinuousOn (fun x : ℝ × ℂ => q * G (x.1 * q) x.2)
          (Icc (0 : ℝ) 1 ×ˢ Metric.ball z₀ R₀) := by
        have hmap : ContinuousOn (fun x : ℝ × ℂ => ((x.1 : ℂ) * q, x.2))
            (Icc (0 : ℝ) 1 ×ˢ Metric.ball z₀ R₀) := by
          apply ContinuousOn.prodMk
          · exact ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).continuousOn
          · exact continuous_snd.continuousOn
        have hmaps : MapsTo (fun x : ℝ × ℂ => ((x.1 : ℂ) * q, x.2))
            (Icc (0 : ℝ) 1 ×ˢ Metric.ball z₀ R₀) (layerTimeRoom r ×ˢ Metric.ball z₀ R₀) := by
          rintro ⟨σ, y⟩ ⟨hσ, hy⟩
          exact ⟨layerTimeRoom_star hqP hσ, hy⟩
        exact continuousOn_const.mul (hG.continuousOn.comp hmap hmaps)
      have hLipq : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Metric.ball z₀ R₀,
          ∀ y' ∈ Metric.ball z₀ R₀,
          ‖q * G (σ * q) y - q * G (σ * q) y'‖ ≤ (1 + r) * max L 0 * ‖y - y'‖ := by
        intro σ hσ y hy y' hy'
        have hσP : (σ : ℂ) * q ∈ layerTimeRoom r := layerTimeRoom_star hqP hσ
        rw [← mul_sub, norm_mul]
        calc ‖q‖ * ‖G ((σ : ℂ) * q) y - G ((σ : ℂ) * q) y'‖
            ≤ (1 + r) * (max L 0 * ‖y - y'‖) :=
              mul_le_mul (layerTimeRoom_norm_le hr hqP)
                (hLip0 ((σ : ℂ) * q) hσP y hy y' hy') (norm_nonneg _) (by linarith)
          _ = (1 + r) * max L 0 * ‖y - y'‖ := by ring
      have huniq := volterra_eq_of_continuousOn (Ω := Metric.ball z₀ R₀)
        (F := fun σ y => q * G (σ * q) y) (L := (1 + r) * max L 0) hFc hLipq hLip12
        ha hb haΩ hbΩ hae hbe
      have hfin := huniq 1 ⟨zero_le_one, le_rfl⟩
      rw [hV]
      simpa [hq, mul_one] using hfin
  -- the integrand at each parameter is continuous on the unit interval
  have hFp_cont : ∀ p ∈ layerTimeRoom r,
      ContinuousOn (fun σ : ℝ => p * G (σ * p) (u p σ)) (Icc (0 : ℝ) 1) := by
    intro p hp
    have hmap : ContinuousOn (fun σ : ℝ => (((σ : ℂ) * p), u p σ)) (Icc (0 : ℝ) 1) :=
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn).prodMk (hu_cont p hp)
    have hmaps : MapsTo (fun σ : ℝ => (((σ : ℂ) * p), u p σ)) (Icc (0 : ℝ) 1)
        (layerTimeRoom r ×ˢ Metric.ball z₀ R₀) := by
      intro σ hσ
      exact ⟨layerTimeRoom_star hp hσ, hu_ball p hp σ hσ⟩
    exact continuousOn_const.mul (hG.continuousOn.comp hmap hmaps)
  -- the equation holds at every interior point of the scaled ray
  have hODE : ∀ p ∈ layerTimeRoom r, p ≠ 0 → ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv V ((t : ℂ) * p) = G ((t : ℂ) * p) (V ((t : ℂ) * p)) := by
    intro p hp hp0 t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hqP : (t : ℂ) * p ∈ layerTimeRoom r := layerTimeRoom_star hp htI
    have hq0 : (t : ℂ) * p ≠ 0 := by
      intro h
      rcases mul_eq_zero.mp h with h1 | h1
      · exact (Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)) h1
      · exact hp0 h1
    have hcontF : ContinuousAt (fun σ : ℝ => p * G (σ * p) (u p σ)) t :=
      ((hFp_cont p hp).mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds ht.1 ht.2)
    have hInt : IntervalIntegrable (fun σ : ℝ => p * G (σ * p) (u p σ)) volume 0 t :=
      ((hFp_cont p hp).mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hmeas : StronglyMeasurableAtFilter (fun σ : ℝ => p * G (σ * p) (u p σ))
        (nhds t) volume :=
      ((hFp_cont p hp).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hderivInt := intervalIntegral.integral_hasDerivAt_right hInt hmeas hcontF
    have hev : (fun σ : ℝ => u p σ)
        =ᶠ[nhds t] fun σ : ℝ => u₀ + ∫ x in (0 : ℝ)..σ, p * G (x * p) (u p x) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with σ hσ
      exact (hueq p hp σ hσ).2
    have hderiv_u : HasDerivAt (fun σ : ℝ => u p σ) (p * G (t * p) (u p t)) t :=
      (hderivInt.const_add u₀).congr_of_eventuallyEq hev
    have hVderiv : HasDerivAt V (deriv V ((t : ℂ) * p)) ((t : ℂ) * p) :=
      (hVana _ hqP).differentiableAt.hasDerivAt
    have hinner : HasDerivAt (fun σ : ℝ => (σ : ℂ) * p) ((1 : ℂ) * p) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const p
    have hchain : HasDerivAt (fun σ : ℝ => V ((σ : ℂ) * p))
        (deriv V ((t : ℂ) * p) * p) t := by
      have h := hVderiv.comp t hinner
      simpa [Function.comp_def] using h
    have hev2 : (fun σ : ℝ => V ((σ : ℂ) * p)) =ᶠ[nhds t] fun σ : ℝ => u p σ := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with σ hσ
      exact (hu_scale p hp σ hσ).symm
    have hderivEq : deriv V ((t : ℂ) * p) * p = p * G (t * p) (u p t) :=
      (hchain.congr_of_eventuallyEq hev2.symm).unique hderiv_u
    have hut : u p t = V ((t : ℂ) * p) := hu_scale p hp t htI
    rw [hut] at hderivEq
    have h1 : deriv V ((t : ℂ) * p) * p = G ((t : ℂ) * p) (V ((t : ℂ) * p)) * p := by
      rw [hderivEq]
      ring
    exact mul_right_cancel₀ hp0 h1
  -- the derivative of the trajectory is continuous
  have hderivCont : ContinuousOn (fun x : ℂ => deriv V x) (layerTimeRoom r) :=
    (hVana.deriv_of_isOpen hPopen).continuousOn
  have hGcomp : ContinuousOn (fun x : ℂ => G x (V x)) (layerTimeRoom r) := by
    have hpair : AnalyticOnNhd ℂ (fun x : ℂ => (x, V x)) (layerTimeRoom r) :=
      analyticOnNhd_id.prod hVana
    have hmaps : MapsTo (fun x : ℂ => (x, V x)) (layerTimeRoom r)
        (layerTimeRoom r ×ˢ Metric.ball z₀ R₀) := by
      intro x hx
      refine ⟨hx, ?_⟩
      have h := hu_ball x hx 1 ⟨zero_le_one, le_rfl⟩
      simpa [hV] using h
    have hcomp := hG.comp hpair hmaps
    simpa [Function.comp_def] using hcomp.continuousOn
  have hphi : ContinuousOn (fun x : ℂ => deriv V x - G x (V x)) (layerTimeRoom r) :=
    hderivCont.sub hGcomp
  -- two real sequences tending to zero and to one
  have hseq0R : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2) : ℝ)) atTop (nhds 0) := by
    have hbase : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1 + 1) : ℝ)) atTop (nhds 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr ?_
      intro n
      simp only [Function.comp_def]
      push_cast
      ring
    refine Tendsto.congr' ?_ hbase
    filter_upwards with n
    ring
  have hseq0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (nhds 0) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hseq0R
    simpa [Function.comp_def] using h
  have hseq1 : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (nhds 1) := by
    have hreal : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2) : ℝ)) atTop (nhds (1 - 0)) :=
      Tendsto.sub tendsto_const_nhds hseq0R
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa [Function.comp_def] using h
  -- the equation holds off the origin
  have hphi_ne : ∀ q ∈ layerTimeRoom r, q ≠ 0 → deriv V q = G q (V q) := by
    intro q hq hq0
    have hzero : ∀ n : ℕ,
        deriv V (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * q)
          = G (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * q)
              (V (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * q)) := by
      intro n
      have hx : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      exact hODE q hq hq0 _ ⟨by linarith, by linarith⟩
    have htend : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * q)
        atTop (nhds q) := by
      have h4 : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * q)
          atTop (nhds (1 * q)) := Tendsto.mul hseq1 tendsto_const_nhds
      simpa using h4
    have hcont : ContinuousAt (fun x : ℂ => deriv V x - G x (V x)) q :=
      hphi.continuousAt (hPopen.mem_nhds hq)
    have h1 : Tendsto (fun n : ℕ =>
        deriv V (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * q)
          - G (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * q)
              (V (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * q)))
        atTop (nhds (deriv V q - G q (V q))) := hcont.tendsto.comp htend
    have h2 : (fun n : ℕ =>
        deriv V (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * q)
          - G (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * q)
              (V (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * q))) = fun _ => 0 :=
      funext fun n => sub_eq_zero.mpr (hzero n)
    rw [h2] at h1
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hphi_zero : ∀ q ∈ layerTimeRoom r, deriv V q = G q (V q) := by
    intro q hq
    by_cases hq0 : q = 0
    · subst hq0
      have hzero : ∀ n : ℕ,
          deriv V (((1 / ((n : ℝ) + 2) : ℝ) : ℂ))
            = G (((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) (V (((1 / ((n : ℝ) + 2) : ℝ) : ℂ))) := by
        intro n
        have hx : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        have hlt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        have h := hODE 1 hP1 one_ne_zero (1 / ((n : ℝ) + 2) : ℝ) ⟨hx, hlt1⟩
        simpa using h
      have hcont : ContinuousAt (fun x : ℂ => deriv V x - G x (V x)) 0 :=
        hphi.continuousAt (hPopen.mem_nhds hP0)
      have h1 : Tendsto (fun n : ℕ =>
          deriv V (((1 / ((n : ℝ) + 2) : ℝ) : ℂ))
            - G (((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) (V (((1 / ((n : ℝ) + 2) : ℝ) : ℂ))))
          atTop (nhds (deriv V 0 - G 0 (V 0))) := hcont.tendsto.comp hseq0
      have h2 : (fun n : ℕ =>
          deriv V (((1 / ((n : ℝ) + 2) : ℝ) : ℂ))
            - G (((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) (V (((1 / ((n : ℝ) + 2) : ℝ) : ℂ)))) =
          fun _ => 0 :=
        funext fun n => sub_eq_zero.mpr (hzero n)
      rw [h2] at h1
      exact sub_eq_zero.mp (tendsto_nhds_unique h1 tendsto_const_nhds)
    · exact hphi_ne q hq hq0
  refine ⟨V, hV0, ?_⟩
  intro s hs
  refine ⟨?_, ?_⟩
  · have h := (hVana s hs).differentiableAt.hasDerivAt
    rw [hphi_zero s hs] at h
    exact h
  · have h := hu_ball s hs 1 ⟨zero_le_one, le_rfl⟩
    simpa [hV, dist_eq_norm] using h

end Hilbert16.OneRateLayers
