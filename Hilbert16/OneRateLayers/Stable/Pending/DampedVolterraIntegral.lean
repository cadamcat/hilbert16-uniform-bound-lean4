import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-!
# Variation of constants for the damping propagator
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set MeasureTheory

/-- Product rule for complex-valued functions of a real variable. -/
private lemma hasDerivAt_mul_complex {u v : ℝ → ℂ} {u' v' : ℂ} {x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun y => u y * v y) (u x * v' + u' * v x) x := by
  have hmul : HasFDerivAt (fun y : ℝ => ContinuousLinearMap.mul ℝ ℂ (u y))
      ((ContinuousLinearMap.mul ℝ ℂ) ∘SL ContinuousLinearMap.toSpanSingleton ℝ u') x :=
    (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.mul ℝ ℂ)).comp x hu.hasFDerivAt
  have key := hmul.clm_apply hv.hasFDerivAt
  have hd := key.hasDerivAt
  convert hd using 1
  · ext y
    rfl
  · simp

/-- Derivative of the exponential of a real multiple: `d/ds exp (-(lam s)) = -lam exp (-(lam s))`. -/
private lemma hasDerivAt_exp_neg_mul (lam : ℂ) (x : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-(lam * s))) (Complex.exp (-(lam * x)) * (-lam)) x := by
  have hmul : HasFDerivAt (fun s : ℝ => lam * (s : ℂ))
      ((ContinuousLinearMap.mul ℝ ℂ lam) ∘SL Complex.ofRealCLM) x :=
    (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.mul ℝ ℂ lam)).comp x
      Complex.ofRealCLM.hasFDerivAt
  have hlin : HasDerivAt (fun s : ℝ => lam * (s : ℂ)) lam x := by
    have := hmul.hasDerivAt
    simpa using this
  have hexpC : HasDerivAt Complex.exp (Complex.exp (-(lam * (x : ℂ)))) (-(lam * (x : ℂ))) := by
    simpa [Complex.exp_eq_exp_ℂ] using (hasDerivAt_exp (𝕂 := ℂ) (x := -(lam * (x : ℂ))))
  exact hexpC.comp x hlin.neg

/-- The damping kernel factors through the exponential: `exp (-(lam (τ - σ))) = exp (-(lam τ)) exp (lam σ)`. -/
private lemma damped_exp_kernel (lam : ℂ) (τ σ : ℝ) :
    Complex.exp (-(lam * (τ - σ))) = Complex.exp (-(lam * τ)) * Complex.exp (lam * σ) := by
  rw [← Complex.exp_add]
  congr 1
  ring

/-- The damped Volterra integral as a constant multiple of the primitive of `exp (lam σ) f σ`. -/
private lemma damped_integral_eq (lam : ℂ) (f : ℝ → ℂ) (τ : ℝ) :
    (∫ σ in (0 : ℝ)..τ, Complex.exp (-(lam * (τ - σ))) * f σ) =
      Complex.exp (-(lam * τ)) * ∫ σ in (0 : ℝ)..τ, Complex.exp (lam * σ) * f σ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr ?_
  intro σ _
  show Complex.exp (-(lam * (τ - σ))) * f σ =
    Complex.exp (-(lam * τ)) * (Complex.exp (lam * σ) * f σ)
  rw [damped_exp_kernel]
  ring

/-- Fundamental theorem of calculus for the primitive of `exp (lam σ) f σ`, away from the
endpoints. -/
private lemma hasDerivAt_integral_exp_mul {lam : ℂ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => ∫ σ in (0 : ℝ)..s, Complex.exp (lam * σ) * f σ)
      (Complex.exp (lam * x) * f x) x := by
  have hcont : ContinuousOn (fun σ : ℝ => Complex.exp (lam * σ) * f σ) (Icc (0 : ℝ) 1) := by
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    ⟨Icc (0 : ℝ) 1, Icc_mem_nhds hx.1 hx.2, hcont.aestronglyMeasurable measurableSet_Icc⟩
    (hcont.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- The variation-of-constants expression `s ↦ exp (-(lam s)) (y₀ + ∫₀^s exp (lam σ) f σ)`
solves the damped field equation: its derivative is `-lam u + f`. -/
private lemma hasDerivAt_damped_volterra {lam y₀ : ℂ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun s : ℝ => Complex.exp (-(lam * s)) *
        (y₀ + ∫ σ in (0 : ℝ)..s, Complex.exp (lam * σ) * f σ))
      (-lam * (Complex.exp (-(lam * x)) *
        (y₀ + ∫ σ in (0 : ℝ)..x, Complex.exp (lam * σ) * f σ)) + f x) x := by
  have hF := hasDerivAt_integral_exp_mul (lam := lam) (f := f) hf hx
  have hB : HasDerivAt (fun s : ℝ => y₀ + ∫ σ in (0 : ℝ)..s, Complex.exp (lam * σ) * f σ)
      (Complex.exp (lam * x) * f x) x := hF.const_add y₀
  have h_exp := hasDerivAt_exp_neg_mul (lam := lam) (x := x)
  have h := hasDerivAt_mul_complex h_exp hB
  have hk : Complex.exp (-(lam * x)) * Complex.exp (lam * x) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  refine h.congr_deriv ?_
  calc Complex.exp (-(lam * x)) * (Complex.exp (lam * x) * f x) +
        (Complex.exp (-(lam * x)) * (-lam)) * (y₀ + ∫ σ in (0 : ℝ)..x, Complex.exp (lam * σ) * f σ)
      = (Complex.exp (-(lam * x)) * Complex.exp (lam * x)) * f x +
        (Complex.exp (-(lam * x)) * (-lam)) * (y₀ + ∫ σ in (0 : ℝ)..x, Complex.exp (lam * σ) * f σ) := by
        ring
    _ = f x + (Complex.exp (-(lam * x)) * (-lam)) *
        (y₀ + ∫ σ in (0 : ℝ)..x, Complex.exp (lam * σ) * f σ) := by rw [hk, one_mul]
    _ = -lam * (Complex.exp (-(lam * x)) *
        (y₀ + ∫ σ in (0 : ℝ)..x, Complex.exp (lam * σ) * f σ)) + f x := by ring

/- Proof sketch (`07-regular.tex:41–45`, variation of constants). Write `e^{-lam (τ - σ)} = e^{-lam τ} e^{lam σ}`, so
`u τ = e^{-lam τ} (y₀ + F τ)` on `[0, 1]` with `F τ = ∫ σ in 0..τ, e^{lam σ} f σ`. For `τ ∈ Ioo 0 1`, `F` has derivative
`e^{lam τ} f τ` (`intervalIntegral.integral_hasDerivAt_right`, `f` continuous at interior points), so `u` has derivative
`-lam u τ + f τ` there (product rule, `Complex.exp` chain rule); `u` is continuous on `[0, 1]` and the derivative
`-lam u + f` is continuous on `[0, 1]`, hence integrable. FTC on `[0, τ]`
(`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`) gives `u τ - u 0 = ∫₀^τ (-lam u + f)`, and `u 0 = y₀` from
`heq 0`. -/
/-- A solution of the Volterra equation with the damping propagator solves the integral equation of the damped field
`-lam u + f`. -/
theorem damped_volterra_integral_form {lam y₀ : ℂ} {f u : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hu : ContinuousOn u (Icc 0 1))
    (heq : ∀ τ ∈ Icc (0 : ℝ) 1, u τ = Complex.exp (-(lam * τ)) * y₀ +
      ∫ σ in (0 : ℝ)..τ, Complex.exp (-(lam * (τ - σ))) * f σ) :
    ∀ τ ∈ Icc (0 : ℝ) 1, u τ = y₀ + ∫ σ in (0 : ℝ)..τ, (-lam * u σ + f σ) := by
  intro τ hτ
  let G : ℝ → ℂ := fun s => Complex.exp (-(lam * s)) *
    (y₀ + ∫ σ in (0 : ℝ)..s, Complex.exp (lam * σ) * f σ)
  have hu_eq : ∀ s ∈ Icc (0 : ℝ) 1, u s = G s := by
    intro s hs
    show u s = Complex.exp (-(lam * s)) * (y₀ + ∫ σ in (0 : ℝ)..s, Complex.exp (lam * σ) * f σ)
    rw [heq s hs, damped_integral_eq]
    ring
  have hG_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G (-lam * G x + f x) x := by
    intro x hx
    exact hasDerivAt_damped_volterra hf hx
  have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hτ.2
  have hG_cont : ContinuousOn G (Icc (0 : ℝ) τ) :=
    (hu.mono hsub).congr (fun x hx => (hu_eq x (hsub hx)).symm)
  have hint : IntervalIntegrable (fun σ => -lam * G σ + f σ) volume (0 : ℝ) τ := by
    apply ContinuousOn.intervalIntegrable_of_Icc hτ.1
    exact (continuousOn_const.mul hG_cont).add (hf.mono hsub)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 hG_cont
    (fun x hx => hG_deriv x ⟨hx.1, lt_of_lt_of_le hx.2 hτ.2⟩) hint
  have hG0 : G 0 = y₀ := by
    show Complex.exp (-(lam * (0 : ℝ))) *
      (y₀ + ∫ σ in (0 : ℝ)..(0 : ℝ), Complex.exp (lam * σ) * f σ) = y₀
    simp
  have hGτ : G τ = u τ := (hu_eq τ hτ).symm
  have hcongr : (∫ σ in (0 : ℝ)..τ, (-lam * u σ + f σ)) =
      ∫ σ in (0 : ℝ)..τ, (-lam * G σ + f σ) := by
    apply intervalIntegral.integral_congr
    intro σ hσ
    have hσ' : σ ∈ Icc (0 : ℝ) τ := by
      rwa [uIcc_of_le hτ.1] at hσ
    show -lam * u σ + f σ = -lam * G σ + f σ
    rw [hu_eq σ (hsub hσ')]
  rw [hcongr, hFTC, hG0, hGτ]
  ring

end Hilbert16.OneRateLayers
