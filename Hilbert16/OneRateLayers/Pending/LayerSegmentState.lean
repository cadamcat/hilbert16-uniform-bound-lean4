import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Slow-time derivative of a segment solution
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter MeasureTheory

/- Proof sketch. Put `τ s = (q * s - D₀) / v`; for `s` in the interval `τ s ∈ [0, 1)`. The integrand is continuous on `Icc 0 1`, so `τ ↦ ∫ σ in 0..τ, G σ (u σ)` has right derivative `G τ (u τ)` at `τ s` (`intervalIntegral.integral_hasDerivWithinAt_right` with `ContinuousOn.stronglyMeasurableAtFilter`). Hence `u` has right derivative `G τ (u τ)` within `Icc (τ s) 1` (congruence with the integral formula, which holds on `Icc 0 1`), which is a neighbourhood within `Ici (τ s)` since `τ s < 1`. Compose with the increasing affine map `τ` (`HasDerivWithinAt.scomp`, it maps `Ici s` into `Ici (τ s)`; derivative `q / v`), then take real parts (`Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt`). -/
/-- Reparametrized by the slow time `s` with `q s = D₀ + τ v`, the real part of a solution of a Volterra equation has the expected right derivative. -/
theorem layerSegment_state_hasDerivWithinAt {G : ℝ → ℂ → ℂ} {u : ℝ → ℂ} {y₀ : ℂ}
    (hu : ∀ τ ∈ Icc (0 : ℝ) 1, u τ = y₀ + ∫ σ in (0 : ℝ)..τ, G σ (u σ))
    (hcont : ContinuousOn (fun σ => G σ (u σ)) (Icc 0 1)) {q D₀ v : ℝ} (hq : 0 < q) (hv : 0 < v)
    {s : ℝ} (hs : s ∈ Ico (D₀ / q) ((D₀ + v) / q)) :
    HasDerivWithinAt (fun s => (u ((q * s - D₀) / v)).re)
      (q / v * (G ((q * s - D₀) / v) (u ((q * s - D₀) / v))).re) (Ici s) s := by
  let τ : ℝ → ℝ := fun x => (q * x - D₀) / v
  have hlow : D₀ ≤ q * s := by
    have h := (div_le_iff₀ hq).1 hs.1
    nlinarith
  have hhigh : q * s < D₀ + v := by
    have h := (lt_div_iff₀ hq).1 hs.2
    nlinarith
  have hτ : τ s ∈ Ico (0 : ℝ) 1 := by
    dsimp [τ]
    constructor
    · exact div_nonneg (sub_nonneg.mpr hlow) (le_of_lt hv)
    · exact (div_lt_one hv).2 (by linarith)
  have hτIcc : τ s ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, le_of_lt hτ.2⟩
  have hτderiv : HasDerivAt τ (q / v) s := by
    have hlinear : HasDerivAt (fun x : ℝ => (q / v) * x) (q / v) s := by
      have h := ((q / v) • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := s)
      convert h.hasDerivAt using 1
      · funext x
        simp [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      · simp [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    have h := hlinear.sub_const (D₀ / v)
    convert h using 1
    · funext x
      dsimp [τ]
      field_simp [hv.ne']
  have hτmaps : MapsTo τ (Ici s) (Ici (τ s)) := by
    intro x hx
    dsimp [τ]
    apply (div_le_div_iff₀ hv hv).2
    nlinarith [mul_le_mul_of_nonneg_left hx hq.le]
  let f : ℝ → ℂ := fun σ => G σ (u σ)
  have hfcontτ : ContinuousOn f (Icc (0 : ℝ) (τ s)) :=
    hcont.mono (by
      intro x hx
      exact ⟨hx.1, le_trans hx.2 (le_of_lt hτ.2)⟩)
  have hfint : IntervalIntegrable f volume 0 (τ s) :=
    hfcontτ.intervalIntegrable_of_Icc hτ.1
  letI : Fact (τ s ∈ Icc (0 : ℝ) 1) := ⟨hτIcc⟩
  have hfderiv : HasDerivWithinAt (fun t : ℝ => ∫ σ in (0 : ℝ)..t, f σ)
      (f (τ s)) (Icc 0 1) (τ s) := by
    exact intervalIntegral.integral_hasDerivWithinAt_right hfint
      (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc (τ s))
      (hcont.continuousWithinAt hτIcc)
  have hprim : HasDerivWithinAt (fun t : ℝ => y₀ + ∫ σ in (0 : ℝ)..t, f σ)
      (f (τ s)) (Icc 0 1) (τ s) := by
    simpa only [Pi.add_apply] using hfderiv.const_add y₀
  have hstate : HasDerivWithinAt u (f (τ s)) (Icc 0 1) (τ s) := by
    refine hprim.congr ?_ ?_
    · intro t ht
      exact hu t ht
    · exact hu (τ s) hτIcc
  have hIcc_mem : Icc (0 : ℝ) 1 ∈ nhdsWithin (τ s) (Ici (τ s)) := by
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [Iio_mem_nhds hτ.2] with x hx hxIci
    exact ⟨le_trans hτ.1 hxIci, le_of_lt hx⟩
  have hstateRight : HasDerivWithinAt u (f (τ s)) (Ici (τ s)) (τ s) :=
    hstate.mono_of_mem_nhdsWithin hIcc_mem
  have hcomp : HasDerivWithinAt (fun x => u (τ x))
      ((q / v) • f (τ s)) (Ici s) s :=
    hstateRight.scomp s hτderiv.hasDerivWithinAt hτmaps
  have hreal : HasDerivWithinAt (fun x => (u (τ x)).re)
      (q / v * (f (τ s)).re) (Ici s) s := by
    have h := HasFDerivAt.comp_hasDerivWithinAt s Complex.reCLM.hasFDerivAt hcomp
    convert h using 1
    · funext x
      rfl
    · simp [Complex.reCLM_apply]
  simpa [τ, f] using hreal

end Hilbert16.OneRateLayers
