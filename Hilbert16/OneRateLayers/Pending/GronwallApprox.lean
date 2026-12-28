import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Hilbert16.OneRateLayers.ComparisonDefs
/-!
# Integral inequality for an approximate solution
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter MeasureTheory intervalIntegral Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/- Proof sketch. By FTC (`hyc`) `y` has derivative `G σ (y σ)` within `Icc 0 1` on `Ico 0 1`; `e = y - z` has derivative `G σ (y σ) - G σ (z σ) + F σ` with norm `≤ L σ * ‖e σ‖ + ε`. Let `Λ τ = ∫ σ in 0..τ, L σ` (differentiable, `Λ' = L` by continuity, `0 ≤ Λ τ ≤ Λ`). Compare `‖e τ‖` with `g τ = exp (Λ τ) * (‖e 0‖ + ε * τ)`, which satisfies `g' ≥ L g + ε` (since `exp (Λ τ) ≥ 1`); use `image_le_of_liminf_slope_right_lt_deriv_boundary` (as in the proof of `norm_le_gronwallBound_of_norm_deriv_right_le`) with `g + ε'` and let `ε' → 0`, or apply the constant-coefficient Gronwall after the time change `τ ↦ Λ τ` is avoided by the direct comparison. At `τ = 1`: `‖e 1‖ ≤ exp (Λ 1) * (‖e 0‖ + ε) ≤ (‖e 0‖ + ε) * exp Λ`. -/
/-- If one curve solves a Volterra equation and another solves the same equation up to a defect of size at most `ε`, with integrable Lipschitz weight of total mass at most `Λ` along the two curves, their endpoints differ by at most the initial difference plus `ε`, times `exp Λ`. -/
theorem volterra_gronwall_approx {G : ℝ → ℂ → ℂ} {y z F : ℝ → ℂ} {L : ℝ → ℝ} {ε Λ : ℝ}
    (hy : ∀ τ ∈ Icc (0 : ℝ) 1, y τ = y 0 + ∫ σ in (0 : ℝ)..τ, G σ (y σ))
    (hyc : ContinuousOn (fun σ => G σ (y σ)) (Icc 0 1))
    (hz : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivAt z (G σ (z σ) - F σ) σ)
    (hF : ∀ σ ∈ Icc (0 : ℝ) 1, ‖F σ‖ ≤ ε)
    (hL : ∀ σ ∈ Icc (0 : ℝ) 1, ‖G σ (y σ) - G σ (z σ)‖ ≤ L σ * ‖y σ - z σ‖)
    (hLc : ContinuousOn L (Icc 0 1)) (hL0 : ∀ σ ∈ Icc (0 : ℝ) 1, 0 ≤ L σ)
    (hΛ : ∫ σ in (0 : ℝ)..1, L σ ≤ Λ) :
    ‖y 1 - z 1‖ ≤ (‖y 0 - z 0‖ + ε) * Real.exp Λ := by
  let e : ℝ → ℂ := fun τ => y τ - z τ
  let f : ℝ → ℝ := fun τ => ‖e τ‖
  let A : ℝ → ℝ := fun τ => ∫ σ in (0 : ℝ)..τ, L σ
  let δ : ℝ := ‖e 0‖
  have hε : 0 ≤ ε := le_trans (norm_nonneg (F 0)) (hF 0 (by simp))
  have hGcInt : IntervalIntegrable (fun σ => G σ (y σ)) volume 0 1 :=
    hyc.intervalIntegrable_of_Icc (by norm_num)
  have hLInt : IntervalIntegrable L volume 0 1 :=
    hLc.intervalIntegrable_of_Icc (by norm_num)
  have hAcont : ContinuousOn A (Icc 0 1) := by
    have h := continuousOn_primitive_interval' hLInt (a := (0 : ℝ)) (by simp)
    simpa [A, uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using h
  have hYcont : ContinuousOn y (Icc 0 1) := by
    have hprim : ContinuousOn (fun τ : ℝ => ∫ σ in (0 : ℝ)..τ, G σ (y σ))
        (Icc 0 1) := by
      simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using
        (continuousOn_primitive_interval' hGcInt (a := (0 : ℝ)) (by simp))
    have h' : ContinuousOn (fun τ : ℝ => y 0 + ∫ σ in (0 : ℝ)..τ, G σ (y σ))
        (Icc 0 1) := continuousOn_const.add hprim
    exact h'.congr fun τ hτ => hy τ hτ
  have hZcont : ContinuousOn z (Icc 0 1) := fun τ hτ =>
    (hz τ hτ).continuousAt.continuousWithinAt
  have hfcont : ContinuousOn f (Icc 0 1) := by
    exact continuous_norm.comp_continuousOn (hYcont.sub hZcont)
  have hEderiv : ∀ τ ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt e (G τ (y τ) - (G τ (z τ) - F τ)) (Ici τ) τ := by
    intro τ hτ
    have hτcc : τ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hτ
    have hIcc : Icc (0 : ℝ) 1 ∈ 𝓝[Ioi τ] τ := Icc_mem_nhdsGT_of_mem hτ
    have hIccGE : Icc (0 : ℝ) 1 ∈ 𝓝[Ici τ] τ := Icc_mem_nhdsGE_of_mem hτ
    have hGcIntτ : IntervalIntegrable (fun σ => G σ (y σ)) volume 0 τ :=
      (hyc.mono (Icc_subset_Icc (by norm_num) hτ.2.le)).intervalIntegrable_of_Icc hτ.1
    have hGcR : ContinuousWithinAt (fun σ => G σ (y σ)) (Ioi τ) τ :=
      (hyc τ hτcc).mono_of_mem_nhdsWithin hIcc
    have hGcAEM : AEStronglyMeasurable (fun σ => G σ (y σ)) (volume.restrict (Icc 0 1)) :=
      ContinuousOn.aestronglyMeasurable (μ := volume) hyc measurableSet_Icc
    have hGcSM : StronglyMeasurableAtFilter (fun σ => G σ (y σ)) (𝓝[Ioi τ] τ) volume :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hGcAEM hIcc
    have hFTC := integral_hasDerivWithinAt_right (s := Ici τ) (t := Ioi τ)
      hGcIntτ hGcSM hGcR
    have hEq : (fun u => y u) =ᶠ[𝓝[Ici τ] τ]
        (fun u => y 0 + ∫ σ in (0 : ℝ)..u, G σ (y σ)) := by
      filter_upwards [hIccGE] with u hu
      exact hy u hu
    have hyderiv : HasDerivWithinAt y (G τ (y τ)) (Ici τ) τ :=
      (hFTC.const_add (y 0)).congr_of_eventuallyEq hEq (hy τ hτcc)
    have hzderiv : HasDerivWithinAt z (G τ (z τ) - F τ) (Ioi τ) τ :=
      (hz τ hτcc).hasDerivWithinAt
    exact hyderiv.sub (hzderiv.Ici_of_Ioi)
  have hfSlope : ∀ τ ∈ Ico (0 : ℝ) 1, ∀ r, L τ * f τ + ε < r →
      ∃ᶠ u in 𝓝[>] τ, slope f τ u < r := by
    intro τ hτ r hr
    have hτcc : τ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hτ
    have hnorm : ‖G τ (y τ) - (G τ (z τ) - F τ)‖ ≤ L τ * f τ + ε := by
      calc
        _ = ‖(G τ (y τ) - G τ (z τ)) + F τ‖ := by congr 1 <;> ring
        _ ≤ ‖G τ (y τ) - G τ (z τ)‖ + ‖F τ‖ := norm_add_le _ _
        _ ≤ L τ * ‖y τ - z τ‖ + ε := add_le_add (hL τ hτcc) (hF τ hτcc)
        _ = L τ * f τ + ε := by rfl
    exact (hEderiv τ hτ).liminf_right_slope_norm_le (hnorm.trans_lt hr)
  let B : ℝ → ℝ → ℝ := fun η τ => Real.exp (A τ) * (δ + η + (ε + η) * τ)
  have hBcont : ∀ η, ContinuousOn (B η) (Icc 0 1) := by
    intro η
    have hlin : ContinuousOn (fun τ : ℝ => δ + η + (ε + η) * τ) (Icc 0 1) := by
      fun_prop
    exact (Real.continuous_exp.comp_continuousOn hAcont).mul
      hlin
  have hAderiv : ∀ τ ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt A (L τ) (Ici τ) τ := by
    intro τ hτ
    have hτcc : τ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hτ
    have hIcc : Icc (0 : ℝ) 1 ∈ 𝓝[Ioi τ] τ := Icc_mem_nhdsGT_of_mem hτ
    have hLIntτ : IntervalIntegrable L volume 0 τ :=
      (hLc.mono (Icc_subset_Icc (by norm_num) hτ.2.le)).intervalIntegrable_of_Icc hτ.1
    have hLcR : ContinuousWithinAt L (Ioi τ) τ :=
      (hLc τ hτcc).mono_of_mem_nhdsWithin hIcc
    have hLcAEM : AEStronglyMeasurable L (volume.restrict (Icc 0 1)) :=
      ContinuousOn.aestronglyMeasurable (μ := volume) hLc measurableSet_Icc
    have hLcSM : StronglyMeasurableAtFilter L (𝓝[Ioi τ] τ) volume :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hLcAEM hIcc
    exact integral_hasDerivWithinAt_right (s := Ici τ) (t := Ioi τ) hLIntτ hLcSM hLcR
  have hBderiv : ∀ η τ, τ ∈ Ico (0 : ℝ) 1 →
      HasDerivWithinAt (B η) (L τ * B η τ + (ε + η) * Real.exp (A τ)) (Ici τ) τ := by
    intro η τ hτ
    have hEA : HasDerivWithinAt (fun x => Real.exp (A x))
        (L τ * Real.exp (A τ)) (Ici τ) τ := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (A τ)).comp_hasDerivWithinAt τ (hAderiv τ hτ)
    have hlin : HasDerivWithinAt (fun x => δ + η + (ε + η) * x)
        (ε + η) (Ici τ) τ := by
      convert (hasDerivWithinAt_const τ (Ici τ) (δ + η)).add
          ((hasDerivWithinAt_const τ (Ici τ) (ε + η)).mul
            (hasDerivWithinAt_id τ (Ici τ))) using 1 <;>
        first | rfl | ring
    convert hEA.mul hlin using 1 <;> dsimp [B] <;> ring
  have hStart : ∀ η, 0 < η → f 0 ≤ B η 0 := by
    intro η hη
    have hA0 : A 0 = 0 := by simp [A]
    simpa [B, f, e, hA0, δ] using (le_of_lt hη)
  have hBarrier : ∀ η, 0 < η → ∀ τ ∈ Icc (0 : ℝ) 1, f τ ≤ B η τ := by
    intro η hη
    apply image_le_of_liminf_slope_right_lt_deriv_boundary' hfcont (hfSlope)
    · exact hStart η hη
    · exact hBcont η
    · intro τ hτ
      exact hBderiv η τ hτ
    · intro τ hτ hEq
      have hApos : 0 ≤ A τ := by
        apply intervalIntegral.integral_nonneg hτ.1
        intro σ hσ
        exact hL0 σ (Icc_subset_Icc (by norm_num) hτ.2.le hσ)
      have hexp : 1 ≤ Real.exp (A τ) := by
        exact (Real.one_le_exp_iff.mpr hApos)
      have hcoef : ε < (ε + η) * Real.exp (A τ) := by
        calc
          ε = ε * 1 := by ring
          _ ≤ ε * Real.exp (A τ) := mul_le_mul_of_nonneg_left hexp hε
          _ < (ε + η) * Real.exp (A τ) := by
            exact (mul_lt_mul_of_pos_right (lt_add_of_pos_right ε hη) (Real.exp_pos _))
      change L τ * f τ + ε < L τ * B η τ + (ε + η) * Real.exp (A τ)
      rw [hEq]
      linarith
  have hAtOne : f 1 ≤ Real.exp (A 1) * (δ + ε) := by
    refine le_of_forall_pos_le_add ?_
    intro r hr
    let η : ℝ := r / (2 * Real.exp (A 1))
    have hη : 0 < η := div_pos hr (mul_pos (by norm_num) (Real.exp_pos _))
    have h := hBarrier η hη 1 (by norm_num)
    have hform : B η 1 = Real.exp (A 1) * (δ + ε) + r := by
      dsimp [B, η]
      norm_num
      field_simp
      ring
    exact h.trans_eq hform
  have hΛ' : A 1 ≤ Λ := by simpa [A] using hΛ
  have hδeps : 0 ≤ δ + ε := add_nonneg (norm_nonneg _) hε
  calc
    ‖y 1 - z 1‖ = f 1 := by rfl
    _ ≤ Real.exp (A 1) * (δ + ε) := hAtOne
    _ = (δ + ε) * Real.exp (A 1) := by ring
    _ ≤ (δ + ε) * Real.exp Λ :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hΛ') hδeps

end Hilbert16.OneRateLayers
