import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.ControlledBackgroundFirstVertical
/-!
# Vertical derivative of a dependent logarithm

The triangular identity differentiates in the imaginary direction. Angular speed
controls that derivative, and the first Taylor comparison controls the background.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Finset Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every band room is open: its bounds are strict inequalities of continuous functions. -/
theorem bandRoom_domain_open {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have height : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) height).inter
      (isOpen_lt height (B.continuous_upper.comp Complex.continuous_re)))

private theorem hasDerivAt_ofReal (s : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := by
  simpa using HasDerivAt.ofReal_comp (hasDerivAt_id s)

/-- The derivative of a vertical slice is the imaginary directional derivative. -/
theorem hasDerivAt_verticalSlice {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun v : ℝ => f ((z.re : ℂ) + Complex.I * (v : ℂ)))
      (fderiv ℝ f z Complex.I) z.im := by
  have hline : HasDerivAt (fun v : ℝ => (z.re : ℂ) + Complex.I * (v : ℂ)) Complex.I z.im := by
    have h := HasDerivAt.const_add (z.re : ℂ)
      (HasDerivAt.const_mul Complex.I (hasDerivAt_ofReal z.im))
    simpa using h
  have hpt : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm]
    exact Complex.re_add_im z
  have hf' : HasFDerivAt f (fderiv ℝ f z) ((z.re : ℂ) + Complex.I * (z.im : ℂ)) := by
    rw [hpt]
    exact hf.hasFDerivAt
  simpa [Function.comp_def] using hf'.comp_hasDerivAt z.im hline

theorem realJet_one (f : ℝ → ℂ) : realJet 1 f = deriv f := by
  simp [realJet]

private theorem re_fderiv_apply {f : ℂ → ℂ} {z v : ℂ} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun w => (f w).re) z v = (fderiv ℝ f z v).re := by
  have h : HasFDerivAt (fun w => (f w).re) (Complex.reCLM.comp (fderiv ℝ f z)) z :=
    Complex.reCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]
  rfl

private theorem im_fderiv_apply {f : ℂ → ℂ} {z v : ℂ} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun w => (f w).im) z v = (fderiv ℝ f z v).im := by
  have h : HasFDerivAt (fun w => (f w).im) (Complex.imCLM.comp (fderiv ℝ f z)) z :=
    Complex.imCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- A dependent logarithm differentiates through the triangular identity. -/
theorem dependent_vertical_fderiv (D : BandDetermination P) {z : ℂ} (hz : z ∈ D.domain)
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    fderiv ℝ (D.logarithm i) z Complex.I =
      (∑ l, (F.coefficient i l : ℂ) * Complex.exp (D.logarithm l z) *
          fderiv ℝ (D.logarithm l) z Complex.I) +
        fderiv ℝ (fun w => D.background w i) z Complex.I := by
  have hdom : D.domain ∈ 𝓝 z := D.domain_open.mem_nhds hz
  have hdiff : ∀ j : Fin m, DifferentiableAt ℝ (D.logarithm j) z := fun j =>
    ((D.logarithm_smooth j).differentiableOn (by simp)).differentiableAt hdom
  have hbg : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => D.background w i) D.domain :=
    (ContinuousLinearMap.proj (R := ℝ) i : ComplexSpace m →L[ℝ] ℂ).contDiff.comp_contDiffOn
      D.background_smooth
  have hdiffb : DifferentiableAt ℝ (fun w => D.background w i) z :=
    (hbg.differentiableOn (by simp)).differentiableAt hdom
  have hcongr : (fun w => D.logarithm i w) =ᶠ[𝓝 z]
      fun w => (∑ j, (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) +
        D.background w i :=
    (show ∀ᶠ w in 𝓝 z, w ∈ D.domain from hdom).mono
      (fun w hw => D.dependency_identity w hw i hi)
  have hterm : ∀ j : Fin m, DifferentiableAt ℝ
      (fun w => (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) z :=
    fun j => ((hdiff j).cexp).const_mul _
  have hsum : DifferentiableAt ℝ
      (fun w => ∑ j, (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) z :=
    DifferentiableAt.fun_sum fun j _ => hterm j
  have hone : ∀ j : Fin m,
      fderiv ℝ (fun w => (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) z =
        (F.coefficient i j : ℂ) •
          (Complex.exp (D.logarithm j z) • fderiv ℝ (D.logarithm j) z) := by
    intro j
    rw [fderiv_const_mul ((hdiff j).cexp) _, ((hdiff j).hasFDerivAt.cexp).fderiv]
  rw [hcongr.fderiv_eq]
  have hadd : fderiv ℝ (fun w =>
        (∑ j, (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) +
          D.background w i) z =
      fderiv ℝ (fun w => ∑ j, (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) z +
        fderiv ℝ (fun w => D.background w i) z :=
    fderiv_add hsum hdiffb
  have hpoint : ∀ j : Fin m,
      (fderiv ℝ (fun w => (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) z) Complex.I =
        (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j z) *
          fderiv ℝ (D.logarithm j) z Complex.I := by
    intro j
    rw [hone j, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    ac_rfl
  rw [hadd, add_apply, fderiv_fun_sum (fun j _ => hterm j)]
  rw [_root_.sum_apply (s := (Finset.univ : Finset (Fin m)))
    (f := fun j => fderiv ℝ (fun w => (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) z)
    Complex.I]
  rw [Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hpoint j]

/-- Terms strictly before the first positive coefficient do not contribute. -/
theorem sum_leading_and_later {σ : Fin m} (f : Fin m → ℂ)
    (hzero : ∀ l, l < σ → f l = 0) :
    ∑ l, f l = f σ + ∑ l ∈ Finset.univ.filter (fun l => σ < l), f l := by
  have hcompl : ∑ l, f l = f σ + ∑ l ∈ ({σ} : Finset (Fin m))ᶜ, f l :=
    Fintype.sum_eq_add_sum_compl σ f
  have hnot : ∑ l ∈ ({σ}ᶜ : Finset (Fin m)).filter (fun l => ¬ σ < l), f l = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton] at hl
    exact hzero l (lt_of_le_of_ne (le_of_not_gt hl.2) hl.1)
  have htail : ∑ l ∈ ({σ} : Finset (Fin m))ᶜ, f l =
      ∑ l ∈ ({σ} : Finset (Fin m))ᶜ.filter (fun l => σ < l), f l := by
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (({σ} : Finset (Fin m))ᶜ) (fun l => σ < l) f
    rw [hnot, add_zero] at hsplit
    exact hsplit.symm
  have hset : ({σ} : Finset (Fin m))ᶜ.filter (fun l => σ < l) =
      Finset.univ.filter (fun l => σ < l) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton, Finset.mem_univ,
      true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.ne.symm, h⟩⟩
  rw [hcompl, htail, hset]

private theorem log_differentiable (G : AngularGeometry P) (sign : Bool) (j i : Fin m) {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) :
    DifferentiableAt ℝ ((G.determination sign j).logarithm i) z :=
  (((G.determination sign j).logarithm_smooth i).contDiffAt
    ((G.determination sign j).domain_open.mem_nhds
      (G.domain_inside sign j hz))).differentiableAt (by simp)

/-- Angular speed makes the imaginary directional derivative comparable to the rate. -/
theorem norm_vertical_log_ge (G : AngularGeometry P) {sign : Bool} {j i : Fin m}
    (hji : j ≤ i) {z : ℂ} (hz : z ∈ (G.room sign j).domain) :
    (1 - G.error.value z.re) * P.rate i z.re ≤
      ‖fderiv ℝ ((G.determination sign j).logarithm i) z Complex.I‖ := by
  set ℓ : ℂ → ℂ := (G.determination sign j).logarithm i
  have hd : DifferentiableAt ℝ ℓ z := log_differentiable G sign j i hz
  have him_ge : (1 - G.error.value z.re) * P.rate i z.re ≤
      fderiv ℝ (fun w => (ℓ w).im) z Complex.I := by
    have h := abs_le.mp (G.angular_speed sign j i z hji hz)
    linarith
  calc (1 - G.error.value z.re) * P.rate i z.re
      ≤ fderiv ℝ (fun w => (ℓ w).im) z Complex.I := him_ge
    _ ≤ |fderiv ℝ (fun w => (ℓ w).im) z Complex.I| := le_abs_self _
    _ = |(fderiv ℝ ℓ z Complex.I).im| := by rw [im_fderiv_apply hd]
    _ ≤ ‖fderiv ℝ ℓ z Complex.I‖ := Complex.abs_im_le_norm _

/-- The same angular bounds give a linear upper bound. -/
theorem norm_vertical_log_le (G : AngularGeometry P) {sign : Bool} {j i : Fin m}
    (hji : j ≤ i) {z : ℂ} (hz : z ∈ (G.room sign j).domain) :
    ‖fderiv ℝ ((G.determination sign j).logarithm i) z Complex.I‖ ≤
      (1 + 2 * G.error.value z.re) * P.rate i z.re := by
  set ℓ : ℂ → ℂ := (G.determination sign j).logarithm i
  have hd : DifferentiableAt ℝ ℓ z := log_differentiable G sign j i hz
  have hstart : (G.room sign i).start < z.re := by
    rw [G.common_start sign i, ← G.common_start sign j]
    exact hz.1
  have hΛ : 0 ≤ P.rate i z.re := (G.rates_positive sign i z.re hstart).le
  have herr : 0 ≤ G.error.value z.re := G.error.nonnegative z.re
  have hre : |fderiv ℝ (fun w => (ℓ w).re) z Complex.I| ≤
      G.error.value z.re * P.rate i z.re :=
    G.vertical_real_speed sign j i z hji hz
  have him : |fderiv ℝ (fun w => (ℓ w).im) z Complex.I| ≤
      (1 + G.error.value z.re) * P.rate i z.re := by
    have h := abs_le.mp (G.angular_speed sign j i z hji hz)
    rw [abs_le]
    constructor <;> linarith
  have hsum : |fderiv ℝ (fun w => (ℓ w).re) z Complex.I| +
      |fderiv ℝ (fun w => (ℓ w).im) z Complex.I| ≤
      (1 + 2 * G.error.value z.re) * P.rate i z.re := by
    linarith
  calc ‖fderiv ℝ ℓ z Complex.I‖
      ≤ |(fderiv ℝ ℓ z Complex.I).re| + |(fderiv ℝ ℓ z Complex.I).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |fderiv ℝ (fun w => (ℓ w).re) z Complex.I| +
          |fderiv ℝ (fun w => (ℓ w).im) z Complex.I| := by
        rw [re_fderiv_apply hd, im_fderiv_apply hd]
    _ ≤ (1 + 2 * G.error.value z.re) * P.rate i z.re := hsum

/-- The exponential modulus stays within the geometry error of the reference logarithm. -/
theorem exp_norm_between (G : AngularGeometry P) {sign : Bool} {j i : Fin m}
    (hji : j ≤ i) {z : ℂ} (hz : z ∈ (G.room sign j).domain) :
    Real.exp (P.referenceLog i z.re - G.error.value z.re) ≤
        ‖Complex.exp ((G.determination sign j).logarithm i z)‖ ∧
      ‖Complex.exp ((G.determination sign j).logarithm i z)‖ ≤
        Real.exp (P.referenceLog i z.re + G.error.value z.re) := by
  have hre := abs_le.mp (G.angular_real sign j i z hji hz)
  rw [Complex.norm_exp]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

theorem norm_coeff_exp_deriv (c : ℝ) (ℓ δ : ℂ) :
    ‖(c : ℂ) * Complex.exp ℓ * δ‖ = |c| * Real.exp ℓ.re * ‖δ‖ := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]

variable {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The controlled background and the determination background have the same vertical derivative. -/
theorem background_vertical_norm_le (T : ControlledPacketTests F b R ι)
    (hTaylor : 1 ≤ R.taylorOrder) (i : ι) (sign : Bool) (j r : Fin m) {z : ℂ}
    (hz : z ∈ ((T.test i).geometry.room sign j).domain)
    (hf : (T.test i).workingAnchor - R.backstep ≤ z.re) (him : |z.im| ≤ 1) :
    ‖fderiv ℝ (fun w => ((T.test i).geometry.determination sign j).background w r) z
        Complex.I‖ ≤
      (R.taylorOrder + 2 : ℝ) * T.commonBound := by
  let B := T.backgroundControl i sign j r
  let D := (T.test i).geometry.determination sign j
  have heq : (fun w => D.background w r) =ᶠ[𝓝 z] B.value := by
    filter_upwards [(bandRoom_domain_open ((T.test i).geometry.room sign j)).mem_nhds hz]
      with w hw
    exact (T.background_value i sign j r hw).symm
  rw [heq.fderiv_eq]
  have hdiff : DifferentiableAt ℝ B.value z :=
    (B.smooth.differentiableOn (by norm_cast)).differentiableAt
      (B.domain_open.mem_nhds (T.background_domain i sign j r ⟨hz, hf⟩))
  have hslice := hasDerivAt_verticalSlice hdiff
  have hjet := controlled_background_first_vertical_bound T hTaylor i sign j r hz hf him
  rw [realJet_one, hslice.deriv] at hjet
  exact hjet

end Hilbert16.OneRateLayers
