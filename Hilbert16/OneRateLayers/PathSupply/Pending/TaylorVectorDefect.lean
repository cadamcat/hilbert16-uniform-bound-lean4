import Hilbert16.Blueprint.Controls
/-! # Antiholomorphic defect of a first-order Taylor extension -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

private theorem hasFDerivAt_pointwise_mul {f g : ℂ → ℂ} {f' g' : ℂ →L[ℝ] ℂ}
    {x : ℂ} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => f y * g y) (f x • g' + g x • f') x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf hg ⊢
  have hlinf : (fun h : ℂ => f' h) =O[𝓝 (0 : ℂ)] fun h => h := by
    exact Asymptotics.IsBigO.of_bound ‖f'‖ (Eventually.of_forall fun h => f'.le_opNorm h)
  have hling : (fun h : ℂ => g' h) =O[𝓝 (0 : ℂ)] fun h => h := by
    exact Asymptotics.IsBigO.of_bound ‖g'‖ (Eventually.of_forall fun h => g'.le_opNorm h)
  have hdeltaf : (fun h : ℂ => f (x + h) - f x) =O[𝓝 (0 : ℂ)] fun h => h := by
    have h := hf.isBigO.add hlinf
    convert h using 1 <;> ext h <;> ring
  have hdeltag : (fun h : ℂ => g (x + h) - g x) =O[𝓝 (0 : ℂ)] fun h => h := by
    have h := hg.isBigO.add hling
    convert h using 1 <;> ext h <;> ring
  have hquad : (fun h : ℂ => (f (x + h) - f x) * (g (x + h) - g x)) =o[𝓝 (0 : ℂ)]
      fun h => h := by
    have hpow : (fun h : ℂ => h * h) =o[𝓝 (0 : ℂ)] fun h => h := by
      apply Asymptotics.IsLittleO.of_bound
      intro c hc
      have hball : Metric.ball (0 : ℂ) c ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ hc
      filter_upwards [hball] with h hh
      have hh' : ‖h‖ < c := by simpa [Metric.mem_ball, dist_eq_norm] using hh
      rw [norm_mul]
      nlinarith [norm_nonneg h]
    exact (hdeltaf.mul hdeltag).trans_isLittleO hpow
  have hsum :
      (fun h : ℂ => f x * (g (x + h) - g x - g' h) +
        g x * (f (x + h) - f x - f' h)) =o[𝓝 (0 : ℂ)] fun h => h := by
    exact (hg.const_mul_left (f x)).add (hf.const_mul_left (g x))
  have htotal := hsum.add hquad
  have heq :
      (fun h : ℂ => f x * (g (x + h) - g x - g' h) +
        g x * (f (x + h) - f x - f' h) +
        (f (x + h) - f x) * (g (x + h) - g x)) =
      (fun h => f (x + h) * g (x + h) - f x * g x - (f x • g' + g x • f') h) := by
    funext h
    simp [smul_eq_mul]
    ring
  exact htotal.congr' (Eventually.of_forall fun h => congrFun heq h) .rfl

private theorem deriv_ofReal_comp_at {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ => (f t : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  have hcomp : fderiv ℝ (fun t : ℝ => (f t : ℂ)) x =
      Complex.ofRealCLM.comp (fderiv ℝ f x) := by
    simpa [Function.comp_def] using
      (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  calc
    deriv (fun t : ℝ => (f t : ℂ)) x = fderiv ℝ (fun t : ℝ => (f t : ℂ)) x 1 := by
      rw [fderiv_apply_one_eq_deriv]
    _ = (Complex.ofRealCLM.comp (fderiv ℝ f x)) 1 := by rw [hcomp]
    _ = ((deriv f x : ℝ) : ℂ) := by
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
      exact congrArg (fun y : ℝ => (y : ℂ))
        (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := f) (x := x))

/- Sketch. Put `r t := (ρ t : ℂ)` (smooth by `hρ`). By `realTaylor`, `realJet`:
`realTaylor 1 r w.re w.im = r w.re + I * w.im * deriv r w.re`. Its horizontal derivative
at `z` is `deriv r z.re + I * z.im * deriv (deriv r) z.re`, its vertical one `I * deriv r z.re`,
so the defect `fderiv … 1 + I * fderiv … I` equals `I * z.im * realJet 2 r z.re`, of norm
`|z.im| * ‖realJet 2 r z.re‖ ≤ Cst * |z.im|` by `h2`. -/
/-- The first-order Taylor extension of a smooth real background has antiholomorphic defect
`i v r''(u)`. Source: 02-flags.tex:352–364. -/
theorem realTaylor_one_defect_le (ρ : ℝ → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (Cst : ℝ) (z : ℂ)
    (h2 : ‖realJet 2 (fun t => (ρ t : ℂ)) z.re‖ ≤ Cst) :
    ‖fderiv ℝ (fun w => realTaylor 1 (fun t => (ρ t : ℂ)) w.re w.im) z 1 +
      Complex.I * fderiv ℝ (fun w => realTaylor 1 (fun t => (ρ t : ℂ)) w.re w.im) z
        Complex.I‖ ≤ Cst * |z.im| := by
  let r : ℝ → ℂ := fun t => (ρ t : ℂ)
  have hρD : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hρ2 : ContDiff ℝ 2 ρ := hρ.of_le (by norm_num)
  have hρf : ContDiff ℝ 1 (fderiv ℝ ρ) := by
    exact (contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := 1) (f := ρ)).mp hρ2 |>.2.2
  have hρfD : Differentiable ℝ (fderiv ℝ ρ) := hρf.differentiable (by norm_num)
  have hρ' : Differentiable ℝ (deriv ρ) := by
    have heq : deriv ρ = (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ ρ := by
      funext t
      rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiable.comp hρfD
  have hrD : Differentiable ℝ r := by
    dsimp [r]
    exact Complex.ofRealCLM.differentiable.comp hρD
  have hr' : Differentiable ℝ (deriv r) := by
    have heq : deriv r = fun t => ((deriv ρ t : ℝ) : ℂ) := by
      funext t
      exact deriv_ofReal_comp_at (hρD t)
    rw [heq]
    exact Complex.ofRealCLM.differentiable.comp hρ'
  have hjet : realJet 2 r z.re = deriv (deriv r) z.re := by
    simp [realJet]
  have hTaylor (w : ℂ) :
      realTaylor 1 r w.re w.im = r w.re + Complex.I * (w.im : ℂ) * deriv r w.re := by
    simp [realTaylor, realJet, Finset.sum_range_succ]
  let A : ℂ → ℂ := fun w => r w.re
  let B : ℂ → ℂ := fun w => (w.im : ℂ)
  let C : ℂ → ℂ := fun w => deriv r w.re
  let F : ℂ → ℂ := fun w => A w + Complex.I * (B w * C w)
  have hfun : (fun w => realTaylor 1 r w.re w.im) = F := by
    funext w
    simp [F, A, B, C, hTaylor]
    ring
  have hAHas : HasFDerivAt A ((fderiv ℝ r z.re).comp Complex.reCLM) z := by
    simpa [A, Function.comp_def, Complex.reCLM_apply] using
      (hrD z.re).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
  have hCHas : HasFDerivAt C ((fderiv ℝ (deriv r) z.re).comp Complex.reCLM) z := by
    simpa [C, Function.comp_def, Complex.reCLM_apply] using
      (hr' z.re).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
  have hBHas : HasFDerivAt B (Complex.ofRealCLM.comp Complex.imCLM) z := by
    dsimp [B]
    simpa [Function.comp_def] using
      (Complex.ofRealCLM.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt)
  have hAHas' : HasFDerivAt A (fderiv ℝ A z) z := hAHas.congr_fderiv hAHas.fderiv.symm
  have hBHas' : HasFDerivAt B (fderiv ℝ B z) z := hBHas.congr_fderiv hBHas.fderiv.symm
  have hCHas' : HasFDerivAt C (fderiv ℝ C z) z := hCHas.congr_fderiv hCHas.fderiv.symm
  have hBCHas : HasFDerivAt (fun w => B w * C w)
      (B z • fderiv ℝ C z + C z • fderiv ℝ B z) z :=
    hasFDerivAt_pointwise_mul hBHas' hCHas'
  have hTermHas : HasFDerivAt (fun w => Complex.I * (B w * C w))
      (Complex.I • fderiv ℝ (fun w => B w * C w) z) z := by
    have hfun : (fun w : ℂ => Complex.I * (B w * C w)) =
        Complex.I • (fun w => B w * C w) := by
      funext w
      simp [smul_eq_mul]
    have h := (hBCHas.const_smul Complex.I).congr_of_eventuallyEq
      (Eventually.of_forall fun w => congrFun hfun w)
    have hderiv : Complex.I • (B z • fderiv ℝ C z + C z • fderiv ℝ B z) =
        Complex.I • fderiv ℝ (fun w => B w * C w) z := by
      rw [← hBCHas.fderiv]
    exact h.congr_fderiv hderiv
  have hFHas : HasFDerivAt F
      (fderiv ℝ A z + Complex.I • fderiv ℝ (fun w => B w * C w) z) z := by
    change HasFDerivAt (A + (fun w => Complex.I * (B w * C w))) _ z
    exact hAHas'.add hTermHas
  have hA_one : fderiv ℝ A z 1 = deriv r z.re := by
    rw [hAHas.fderiv]
    simp [Complex.reCLM_apply]
  have hA_I : fderiv ℝ A z Complex.I = 0 := by
    rw [hAHas.fderiv]
    simp [Complex.reCLM_apply]
  have hC_one : fderiv ℝ C z 1 = deriv (deriv r) z.re := by
    rw [hCHas.fderiv]
    simp [Complex.reCLM_apply]
  have hC_I : fderiv ℝ C z Complex.I = 0 := by
    rw [hCHas.fderiv]
    simp [Complex.reCLM_apply]
  have hB_one : fderiv ℝ B z 1 = 0 := by
    rw [hBHas.fderiv]
    simp
  have hB_I : fderiv ℝ B z Complex.I = 1 := by
    rw [hBHas.fderiv]
    simp
  have hH : fderiv ℝ F z 1 = deriv r z.re +
      Complex.I * (z.im : ℂ) * deriv (deriv r) z.re := by
    rw [hFHas.fderiv]
    simp only [add_apply, smul_apply]
    rw [hA_one, hBCHas.fderiv]
    simp only [add_apply, smul_apply]
    rw [hC_one, hB_one]
    simp [B, smul_eq_mul]
    ring
  have hV : fderiv ℝ F z Complex.I = Complex.I * deriv r z.re := by
    rw [hFHas.fderiv]
    simp only [add_apply, smul_apply]
    rw [hA_I, hBCHas.fderiv]
    simp only [add_apply, smul_apply]
    rw [hC_I, hB_I]
    simp [B, C, smul_eq_mul]
  have hidentity :
      fderiv ℝ (fun w => realTaylor 1 r w.re w.im) z 1 +
        Complex.I * fderiv ℝ (fun w => realTaylor 1 r w.re w.im) z Complex.I =
        Complex.I * (z.im : ℂ) * realJet 2 r z.re := by
    rw [hfun, hH, hV, hjet]
    have hI : Complex.I * (Complex.I * deriv r z.re) = -deriv r z.re := by
      calc
        Complex.I * (Complex.I * deriv r z.re) = (Complex.I * Complex.I) * deriv r z.re := by ring
        _ = -deriv r z.re := by rw [← pow_two, Complex.I_sq]; ring
    rw [hI]
    ring
  have h2' : ‖realJet 2 r z.re‖ ≤ Cst := by
    simpa [r] using h2
  rw [hidentity]
  calc
    ‖Complex.I * (z.im : ℂ) * realJet 2 r z.re‖ =
      |z.im| * ‖realJet 2 r z.re‖ := by
        simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |z.im| * Cst :=
      mul_le_mul_of_nonneg_left h2' (abs_nonneg z.im)
    _ = Cst * |z.im| := by ring

end Hilbert16.OneRateLayers.PathSupply
