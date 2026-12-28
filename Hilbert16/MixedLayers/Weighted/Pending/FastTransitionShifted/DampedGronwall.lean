import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.OneRateLayers.Pending.GronwallApprox
/-!
# Comparison of two solutions of a damped equation
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set MeasureTheory intervalIntegral
open scoped Topology

/-- Comparison with a variable-coefficient bound: if a curve `E` has right derivative `E'` on `[0, 1)` with
`‖E' τ‖ ≤ k τ * ‖E τ‖ + c` (`k ≥ 0`, `c ≥ 0`), then `‖E 1‖ ≤ (‖E 0‖ + c) * exp Λ` when `∫₀¹ k ≤ Λ`. -/
theorem norm_le_of_integrated_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E E' : ℝ → X} {k : ℝ → ℝ} {c Λ : ℝ}
    (hE : ∀ τ ∈ Ico (0 : ℝ) 1, HasDerivWithinAt E (E' τ) (Ici τ) τ)
    (hEc : ContinuousOn E (Icc 0 1))
    (hE' : ∀ τ ∈ Ico (0 : ℝ) 1, ‖E' τ‖ ≤ k τ * ‖E τ‖ + c)
    (hkc : ContinuousOn k (Icc 0 1)) (hk0 : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ k τ)
    (hc : 0 ≤ c) (hΛ : ∫ τ in (0 : ℝ)..1, k τ ≤ Λ) :
    ‖E 1‖ ≤ (‖E 0‖ + c) * Real.exp Λ := by
  let f : ℝ → ℝ := fun τ => ‖E τ‖
  let A : ℝ → ℝ := fun τ => ∫ σ in (0 : ℝ)..τ, k σ
  let δ : ℝ := ‖E 0‖
  have hkIntOne : IntervalIntegrable k volume 0 1 :=
    hkc.intervalIntegrable_of_Icc (by norm_num)
  have hAcont : ContinuousOn A (Icc 0 1) := by
    have h := continuousOn_primitive_interval' hkIntOne (a := (0 : ℝ)) (by simp)
    simpa [A, uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using h
  have hfcont : ContinuousOn f (Icc 0 1) :=
    continuous_norm.comp_continuousOn hEc
  have hfSlope : ∀ τ ∈ Ico (0 : ℝ) 1, ∀ r, k τ * f τ + c < r →
      ∃ᶠ u in 𝓝[>] τ, slope f τ u < r := by
    intro τ hτ r hr
    exact (hE τ hτ).liminf_right_slope_norm_le ((hE' τ hτ).trans_lt hr)
  let B : ℝ → ℝ → ℝ := fun η τ => Real.exp (A τ) * (δ + η + (c + η) * τ)
  have hBcont : ∀ η, ContinuousOn (B η) (Icc 0 1) := by
    intro η
    have hlin : ContinuousOn (fun τ : ℝ => δ + η + (c + η) * τ) (Icc 0 1) := by
      fun_prop
    exact (Real.continuous_exp.comp_continuousOn hAcont).mul hlin
  have hAderiv : ∀ τ ∈ Ico (0 : ℝ) 1, HasDerivWithinAt A (k τ) (Ici τ) τ := by
    intro τ hτ
    have hτcc : τ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hτ
    have hIcc : Icc (0 : ℝ) 1 ∈ 𝓝[Ioi τ] τ := Icc_mem_nhdsGT_of_mem hτ
    have hkIntτ : IntervalIntegrable k volume 0 τ :=
      (hkc.mono (Icc_subset_Icc (by norm_num) hτ.2.le)).intervalIntegrable_of_Icc hτ.1
    have hkcR : ContinuousWithinAt k (Ioi τ) τ :=
      (hkc τ hτcc).mono_of_mem_nhdsWithin hIcc
    have hkAEM : AEStronglyMeasurable k (volume.restrict (Icc 0 1)) :=
      ContinuousOn.aestronglyMeasurable (μ := volume) hkc measurableSet_Icc
    have hkSM : StronglyMeasurableAtFilter k (𝓝[Ioi τ] τ) volume :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hkAEM hIcc
    exact integral_hasDerivWithinAt_right (s := Ici τ) (t := Ioi τ) hkIntτ hkSM hkcR
  have hBderiv : ∀ η τ, τ ∈ Ico (0 : ℝ) 1 →
      HasDerivWithinAt (B η) (k τ * B η τ + (c + η) * Real.exp (A τ)) (Ici τ) τ := by
    intro η τ hτ
    have hEA : HasDerivWithinAt (fun x => Real.exp (A x))
        (k τ * Real.exp (A τ)) (Ici τ) τ := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (A τ)).comp_hasDerivWithinAt τ (hAderiv τ hτ)
    have hlin : HasDerivWithinAt (fun x => δ + η + (c + η) * x)
        (c + η) (Ici τ) τ := by
      convert (hasDerivWithinAt_const τ (Ici τ) (δ + η)).add
          ((hasDerivWithinAt_const τ (Ici τ) (c + η)).mul
            (hasDerivWithinAt_id τ (Ici τ))) using 1 <;>
        first | rfl | ring
    convert hEA.mul hlin using 1 <;> dsimp [B] <;> ring
  have hStart : ∀ η, 0 < η → f 0 ≤ B η 0 := by
    intro η hη
    have hA0 : A 0 = 0 := by simp [A]
    show δ ≤ Real.exp (A 0) * (δ + η + (c + η) * 0)
    rw [hA0, Real.exp_zero]
    linarith
  have hBarrier : ∀ η, 0 < η → ∀ τ ∈ Icc (0 : ℝ) 1, f τ ≤ B η τ := by
    intro η hη
    apply image_le_of_liminf_slope_right_lt_deriv_boundary' hfcont hfSlope
    · exact hStart η hη
    · exact hBcont η
    · intro τ hτ
      exact hBderiv η τ hτ
    · intro τ hτ hEq
      have hApos : 0 ≤ A τ := by
        apply intervalIntegral.integral_nonneg hτ.1
        intro σ hσ
        exact hk0 σ (Icc_subset_Icc (by norm_num) hτ.2.le hσ)
      have hexp : 1 ≤ Real.exp (A τ) := Real.one_le_exp_iff.mpr hApos
      have hcoef : c < (c + η) * Real.exp (A τ) := by
        calc
          c = c * 1 := by ring
          _ ≤ c * Real.exp (A τ) := mul_le_mul_of_nonneg_left hexp hc
          _ < (c + η) * Real.exp (A τ) := by
            exact mul_lt_mul_of_pos_right (lt_add_of_pos_right c hη) (Real.exp_pos _)
      change k τ * f τ + c < k τ * B η τ + (c + η) * Real.exp (A τ)
      rw [hEq]
      linarith
  have hAtOne : f 1 ≤ Real.exp (A 1) * (δ + c) := by
    refine le_of_forall_pos_le_add ?_
    intro r hr
    let η : ℝ := r / (2 * Real.exp (A 1))
    have hη : 0 < η := div_pos hr (mul_pos (by norm_num) (Real.exp_pos _))
    have h := hBarrier η hη 1 (by norm_num)
    have hform : B η 1 = Real.exp (A 1) * (δ + c) + r := by
      dsimp [B, η]
      field_simp
      ring
    exact h.trans_eq hform
  have hΛ' : A 1 ≤ Λ := by simpa [A] using hΛ
  have hδc : 0 ≤ δ + c := add_nonneg (norm_nonneg _) hc
  calc
    ‖E 1‖ = f 1 := rfl
    _ ≤ Real.exp (A 1) * (δ + c) := hAtOne
    _ ≤ Real.exp Λ * (δ + c) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hΛ') hδc
    _ = (‖E 0‖ + c) * Real.exp Λ := by ring

/- Proof sketch. Remove the damping: `ỹ τ := exp (a τ) * y τ`, `z̃ τ := exp (a τ) * z τ`, `G̃ τ v := exp (a τ) * G τ (exp (-a τ) * v)`,
`F̃ τ := exp (a τ) * F τ`. Then `ỹ' = G̃ τ (ỹ τ)`, `z̃' = G̃ τ (z̃ τ) + F̃ τ` within `Icc 0 1`, `‖G̃ τ ỹ - G̃ τ z̃‖ ≤ k τ ‖ỹ - z̃‖`
(the factors `exp (± a τ)` cancel) and `‖F̃ τ‖ ≤ exp a.re * ε`. Compare `‖ỹ - z̃‖` with
`B τ := exp (∫₀^τ k) * (‖ỹ 0 - z̃ 0‖ + exp a.re * ε * τ + δ)`, `δ > 0`, by `image_le_of_liminf_slope_right_lt_deriv_boundary` /
`image_norm_le_of_norm_deriv_right_lt_deriv_boundary` (as in the proof of `volterra_gronwall_approx`, which may be reused after
the transformation, or adapted to one-sided derivatives), and let `δ → 0`: `‖ỹ 1 - z̃ 1‖ ≤ e^Λ (‖y 0 - z 0‖ + e^{Re a} ε)`.
Finally `‖y 1 - z 1‖ = e^{-Re a} ‖ỹ 1 - z̃ 1‖` and `e^{-Re a} ≤ 1`. -/
/-- Two solutions of `y' = -a y + G(τ, y)` on `[0, 1]`, one exact and one with a defect of size at most `ε`, with `Re a ≥ 0` and a
Lipschitz weight of total mass at most `Λ` along them, end within `(‖y 0 - z 0‖ + ε) e^Λ` of each other. -/
theorem norm_sub_le_of_damped_gronwall {y z F : ℝ → ℂ} {G : ℝ → ℂ → ℂ} {k : ℝ → ℝ} {a : ℂ} {ε Λ : ℝ}
    (ha : 0 ≤ a.re)
    (hy : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (-a * y τ + G τ (y τ)) (Icc 0 1) τ)
    (hz : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (-a * z τ + G τ (z τ) + F τ) (Icc 0 1) τ)
    (hGy : ContinuousOn (fun τ => G τ (y τ)) (Icc 0 1))
    (hGz : ContinuousOn (fun τ => G τ (z τ)) (Icc 0 1))
    (hFc : ContinuousOn F (Icc 0 1))
    (hF : ∀ τ ∈ Icc (0 : ℝ) 1, ‖F τ‖ ≤ ε)
    (hk : ∀ τ ∈ Icc (0 : ℝ) 1, ‖G τ (y τ) - G τ (z τ)‖ ≤ k τ * ‖y τ - z τ‖)
    (hkc : ContinuousOn k (Icc 0 1)) (hk0 : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ k τ)
    (hΛ : ∫ τ in (0 : ℝ)..1, k τ ≤ Λ) :
    ‖y 1 - z 1‖ ≤ (‖y 0 - z 0‖ + ε) * Real.exp Λ := by
  have hε : 0 ≤ ε := le_trans (norm_nonneg (F 0)) (hF 0 (by simp))
  have hyc : ContinuousOn y (Icc 0 1) := fun τ hτ => (hy τ hτ).continuousWithinAt
  have hzc : ContinuousOn z (Icc 0 1) := fun τ hτ => (hz τ hτ).continuousWithinAt
  -- rescaled curves: `E τ = exp (a τ) (y τ - z τ)` and its derivative `E' τ = exp (a τ) (G τ (y τ) - G τ (z τ) - F τ)`
  let E : ℝ → ℂ := fun τ => Complex.exp (a * (τ : ℂ)) * (y τ - z τ)
  let E' : ℝ → ℂ := fun τ => Complex.exp (a * (τ : ℂ)) * (G τ (y τ) - G τ (z τ) - F τ)
  have hdiff : ∀ τ ∈ Ico (0 : ℝ) 1, HasDerivWithinAt E (E' τ) (Ici τ) τ := by
    intro τ hτ
    have hτcc : τ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hτ
    have hIcc : Icc (0 : ℝ) 1 ∈ 𝓝[Ici τ] τ := Icc_mem_nhdsGE_of_mem hτ
    have hyd : HasDerivWithinAt y (-a * y τ + G τ (y τ)) (Ici τ) τ :=
      (hy τ hτcc).mono_of_mem_nhdsWithin hIcc
    have hzd : HasDerivWithinAt z (-a * z τ + G τ (z τ) + F τ) (Ici τ) τ :=
      (hz τ hτcc).mono_of_mem_nhdsWithin hIcc
    have hl : HasDerivAt (fun x : ℝ => a * (x : ℂ)) a τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul a
    have hprod := (hl.cexp.hasDerivWithinAt).mul (hyd.sub hzd)
    refine hprod.congr_deriv ?_
    simp only [E', Pi.sub_apply]
    ring
  have hEc : ContinuousOn E (Icc 0 1) := by
    have hexpc : Continuous (fun τ : ℝ => Complex.exp (a * (τ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact hexpc.continuousOn.mul (hyc.sub hzc)
  have hnormExp : ∀ τ : ℝ, ‖Complex.exp (a * (τ : ℂ))‖ = Real.exp (a.re * τ) := by
    intro τ
    simp [Complex.norm_exp, Complex.mul_re]
  have hE' : ∀ τ ∈ Ico (0 : ℝ) 1, ‖E' τ‖ ≤ k τ * ‖E τ‖ + Real.exp a.re * ε := by
    intro τ hτ
    have hτcc : τ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hτ
    have hEn : ‖E τ‖ = Real.exp (a.re * τ) * ‖y τ - z τ‖ := by
      simp only [E]
      rw [norm_mul, hnormExp]
    have hE'n : ‖E' τ‖ ≤ Real.exp (a.re * τ) * (k τ * ‖y τ - z τ‖ + ε) := by
      simp only [E']
      rw [norm_mul, hnormExp]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      calc
        ‖G τ (y τ) - G τ (z τ) - F τ‖ ≤ ‖G τ (y τ) - G τ (z τ)‖ + ‖F τ‖ := norm_sub_le _ _
        _ ≤ k τ * ‖y τ - z τ‖ + ε := add_le_add (hk τ hτcc) (hF τ hτcc)
    have hexpLe : Real.exp (a.re * τ) ≤ Real.exp a.re :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right ha hτcc.2)
    have hρε : Real.exp (a.re * τ) * ε ≤ Real.exp a.re * ε :=
      mul_le_mul_of_nonneg_right hexpLe hε
    calc
      ‖E' τ‖ ≤ Real.exp (a.re * τ) * (k τ * ‖y τ - z τ‖ + ε) := hE'n
      _ = k τ * ‖E τ‖ + Real.exp (a.re * τ) * ε := by rw [hEn]; ring
      _ ≤ k τ * ‖E τ‖ + Real.exp a.re * ε := by linarith
  have key := norm_le_of_integrated_bound (E := E) (E' := E') (k := k) (c := Real.exp a.re * ε) (Λ := Λ)
    hdiff hEc hE' hkc hk0 (mul_nonneg (Real.exp_pos _).le hε) hΛ
  have hE1 : ‖E 1‖ = Real.exp a.re * ‖y 1 - z 1‖ := by
    simp only [E]
    rw [norm_mul, Complex.norm_exp]
    simp
  have hE0 : ‖E 0‖ = ‖y 0 - z 0‖ := by
    simp only [E]
    simp
  rw [hE1, hE0] at key
  have hpos : 0 < Real.exp a.re := Real.exp_pos _
  have hM : 0 ≤ Real.exp Λ := (Real.exp_pos _).le
  have hδ : 0 ≤ ‖y 0 - z 0‖ := norm_nonneg _
  have h3 : ‖y 0 - z 0‖ * Real.exp Λ ≤ Real.exp a.re * (‖y 0 - z 0‖ * Real.exp Λ) := by
    have h0 : 0 ≤ ‖y 0 - z 0‖ * Real.exp Λ := mul_nonneg hδ hM
    nlinarith [Real.one_le_exp ha]
  have h2 : Real.exp a.re * ‖y 1 - z 1‖ ≤ Real.exp a.re * ((‖y 0 - z 0‖ + ε) * Real.exp Λ) := by
    nlinarith [key, h3]
  exact le_of_mul_le_mul_left h2 hpos

end Hilbert16.MixedLayers

#print axioms Hilbert16.MixedLayers.norm_le_of_integrated_bound
