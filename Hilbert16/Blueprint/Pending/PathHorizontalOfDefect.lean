import Hilbert16.PackageProofs.PathEstimates.Construction.CxBoundary
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Uniform
import Hilbert16.PackageProofs.PathEstimates.HorizontalPhase
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Shift
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
import Hilbert16.PackageProofs.RetainedContours.Construction.StartRestrictedGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodUnique
import Mathlib.Data.NNReal.Basic
/-! # Horizontal phase from the antiholomorphic defect and the vertical real speed -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

private lemma polylog_rate_le_exponential {A x : ℝ} {n : ℕ}
    (hA : 0 < A) (hx : 1 < x) :
    A * x * (1 + Real.log x) ^ n ≤
      Real.exp ((A * (2 : ℝ) ^ n + (n : ℝ) + 1) * x) := by
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx.le
  have hlog : Real.log x ≤ x := by
    exact (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hbase0 : 0 ≤ 1 + Real.log x := by linarith
  have hbase : 1 + Real.log x ≤ 2 * x := by linarith
  have hxexp : x ≤ Real.exp x := by
    have h := Real.add_one_le_exp x
    linarith
  have hpowexp : x ^ (n + 1) ≤ Real.exp (((n : ℝ) + 1) * x) := by
    calc
      x ^ (n + 1) ≤ Real.exp x ^ (n + 1) :=
        pow_le_pow_left₀ hx0.le hxexp _
      _ = Real.exp (((n : ℝ) + 1) * x) := by
        simpa [Nat.cast_add, Nat.cast_one, mul_comm] using
          (Real.exp_nat_mul x (n + 1)).symm
  have hpoly : x ^ (n + 1) ≤ Real.exp (((n : ℝ) + 1) * x) := hpowexp
  have hcoef : A * (2 : ℝ) ^ n ≤ Real.exp (A * (2 : ℝ) ^ n) := by
    have hk := Real.add_one_le_exp (A * (2 : ℝ) ^ n)
    linarith
  have hcoefx : A * (2 : ℝ) ^ n ≤ A * (2 : ℝ) ^ n * x := by
    have hK : 0 ≤ A * (2 : ℝ) ^ n := by positivity
    nlinarith
  calc
    A * x * (1 + Real.log x) ^ n ≤ A * x * (2 * x) ^ n := by
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_left₀ hbase0 hbase _
      · positivity
    _ = A * (2 : ℝ) ^ n * x ^ (n + 1) := by
      rw [mul_pow, pow_succ]
      ring
    _ ≤ Real.exp (A * (2 : ℝ) ^ n) *
          Real.exp (((n : ℝ) + 1) * x) := by
      exact mul_le_mul hcoef hpoly (by positivity) (by positivity)
    _ = Real.exp (A * (2 : ℝ) ^ n + ((n : ℝ) + 1) * x) := by
      rw [← Real.exp_add]
    _ ≤ Real.exp ((A * (2 : ℝ) ^ n + (n : ℝ) + 1) * x) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hcoefx]

/- Sketch. Let `L := (D sign j).logarithm j`, differentiable at `z` (`logarithm_smooth`,
`(D sign j).domain` open and containing the range by `determination_domain`). Then
`fderiv ℝ (fun w => (L w).im) z 1 = (fderiv ℝ L z 1).im` (chain rule with `Complex.imCLM`),
and `fderiv ℝ L z 1 = ∂̄₂ - I * fderiv ℝ L z I` with `∂̄₂ := fderiv ℝ L z 1 + I * fderiv ℝ L z I`,
so `(fderiv ℝ L z 1).im = ∂̄₂.im - (fderiv ℝ L z I).re` and
`(fderiv ℝ L z I).re = fderiv ℝ (fun w => (L w).re) z I` (`Complex.reCLM`).
Hence `|…| ≤ ‖∂̄₂‖ + error · rate_j` (`vertical_real_speed` with `i = j`). Eventually
`error ≤ 1` (`error.tends_zero`); `rate_j ≤ constant · refLog · (1 + log refLog)^p ≤
exp (c' refLog)` (`first_bounds`, `positive`: `refLog > 1`, `log x ≤ x`). With `hdefect`
at `(sign, j)`: `≤ exp (c refLog) + exp (c' refLog) ≤ exp ((max c c' + 1) refLog)`;
`U` := the maximum of the thresholds and `start`. -/
/-- Far out on the angular range of band `j`, the horizontal derivative of the own band
phase is at most exponential in the reference logarithm once the antiholomorphic defect of
the own logarithm is. Source: 02-flags.tex:389–407; 03-separation.tex:280–290. -/
theorem PathEstimatesBase.horizontal_phase_of_logarithm_defect {m k : ℕ}
    {F : FlagSignature m k} {P : FreePath F} {D : Bool → Fin m → BandDetermination P}
    {N : ℕ} {width start : ℝ} (H : PathEstimatesBase P D N width start)
    (hdefect : ∀ sign j, ∃ c U : ℝ, ∀ z, z ∈ angularRange P j width start → U < z.re →
      ‖fderiv ℝ ((D sign j).logarithm j) z 1 +
        Complex.I * fderiv ℝ ((D sign j).logarithm j) z Complex.I‖ ≤
          Real.exp (c * P.referenceLog j z.re)) :
    ∀ sign j, ∃ c U : ℝ, ∀ z, z ∈ angularRange P j width start → U < z.re →
      |fderiv ℝ (fun w => ((D sign j).logarithm j w).im) z 1| ≤
        Real.exp (c * P.referenceLog j z.re) := by
  intro sign j
  rcases hdefect sign j with ⟨c₀, U₀, hdefect₀⟩
  obtain ⟨U₁, hU₁⟩ := Filter.eventually_atTop.mp
    (H.error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  let cRate : ℝ := H.constant * (2 : ℝ) ^ H.polylogPower +
    (H.polylogPower : ℝ) + 1
  refine ⟨max c₀ cRate + 1, max U₀ U₁, ?_⟩
  intro z hz hU
  have hstart : start < z.re := hz.1
  have hU₀ : U₀ < z.re := (le_max_left _ _).trans_lt hU
  have hU₁' : U₁ ≤ z.re := (le_max_right _ _).trans (le_of_lt hU)
  have herr_lt : H.error.value z.re < 1 := hU₁ z.re hU₁'
  have herr_le : H.error.value z.re ≤ 1 := herr_lt.le
  have href : 1 < P.referenceLog j z.re := (H.positive j z.re hstart).1
  have hrate_pos : 0 < P.rate j z.re := (H.positive j z.re hstart).2
  have hrate_poly := (H.first_bounds j z.re hstart).2
  have hrate_exp : P.rate j z.re ≤
      Real.exp (cRate * P.referenceLog j z.re) := by
    calc
      P.rate j z.re ≤ H.constant * P.referenceLog j z.re *
          (1 + Real.log (P.referenceLog j z.re)) ^ H.polylogPower := hrate_poly
      _ ≤ Real.exp (cRate * P.referenceLog j z.re) := by
        exact polylog_rate_le_exponential H.constant_positive href
  let L : ℂ → ℂ := (D sign j).logarithm j
  have hzD : z ∈ (D sign j).domain := H.determination_domain sign j hz
  have hLat : ContDiffAt ℝ (⊤ : ℕ∞) L z :=
    ((D sign j).logarithm_smooth j).contDiffAt
      ((D sign j).domain_open.mem_nhds hzD)
  have hL : DifferentiableAt ℝ L z := hLat.differentiableAt (by simp)
  have himderiv :
      fderiv ℝ (fun w => (L w).im) z 1 = (fderiv ℝ L z 1).im := by
    change fderiv ℝ (Complex.im ∘ L) z 1 = _
    exact congrArg (fun T : ℂ →L[ℝ] ℝ => T 1)
      (Complex.imCLM.hasFDerivAt.comp z hL.hasFDerivAt).fderiv
  have hredderiv :
      fderiv ℝ (fun w => (L w).re) z Complex.I = (fderiv ℝ L z Complex.I).re := by
    change fderiv ℝ (Complex.re ∘ L) z Complex.I = _
    exact congrArg (fun T : ℂ →L[ℝ] ℝ => T Complex.I)
      (Complex.reCLM.hasFDerivAt.comp z hL.hasFDerivAt).fderiv
  let defect : ℂ := fderiv ℝ L z 1 + Complex.I * fderiv ℝ L z Complex.I
  have hparts : (fderiv ℝ L z 1).im = defect.im - (fderiv ℝ L z Complex.I).re := by
    simp [defect, Complex.add_im, Complex.mul_im]
  have hdefect := hdefect₀ z hz hU₀
  have hvertical := H.vertical_real_speed sign j j z le_rfl hz
  rw [hredderiv] at hvertical
  have himnorm : |defect.im| ≤ ‖defect‖ := Complex.abs_im_le_norm defect
  have htriangle : |defect.im - (fderiv ℝ L z Complex.I).re| ≤
      ‖defect‖ + |(fderiv ℝ L z Complex.I).re| := by
    apply abs_le.mpr
    constructor <;>
      nlinarith [ (abs_le.mp himnorm).1, (abs_le.mp himnorm).2,
        neg_abs_le (fderiv ℝ L z Complex.I).re,
        le_abs_self (fderiv ℝ L z Complex.I).re ]
  have hbase : |fderiv ℝ (fun w => (L w).im) z 1| ≤
      Real.exp (c₀ * P.referenceLog j z.re) +
        H.error.value z.re * P.rate j z.re := by
    calc
      |fderiv ℝ (fun w => (L w).im) z 1| = |defect.im -
          (fderiv ℝ L z Complex.I).re| := by rw [himderiv, hparts]
      _ ≤ ‖defect‖ + |(fderiv ℝ L z Complex.I).re| := htriangle
      _ ≤ Real.exp (c₀ * P.referenceLog j z.re) +
          H.error.value z.re * P.rate j z.re :=
        add_le_add hdefect hvertical
  have herr_rate : H.error.value z.re * P.rate j z.re ≤ P.rate j z.re := by
    calc
      H.error.value z.re * P.rate j z.re ≤ 1 * P.rate j z.re :=
        mul_le_mul_of_nonneg_right herr_le hrate_pos.le
      _ = P.rate j z.re := one_mul _
  have hsum : Real.exp (c₀ * P.referenceLog j z.re) +
      H.error.value z.re * P.rate j z.re ≤
      Real.exp (c₀ * P.referenceLog j z.re) +
        Real.exp (cRate * P.referenceLog j z.re) :=
    add_le_add le_rfl (herr_rate.trans hrate_exp)
  have hsum_exp : Real.exp (c₀ * P.referenceLog j z.re) +
      Real.exp (cRate * P.referenceLog j z.re) ≤
      Real.exp ((max c₀ cRate + 1) * P.referenceLog j z.re) := by
    have harg₀ : c₀ * P.referenceLog j z.re ≤
        max c₀ cRate * P.referenceLog j z.re :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hargRate : cRate * P.referenceLog j z.re ≤
        max c₀ cRate * P.referenceLog j z.re :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hExp : 2 ≤ Real.exp (P.referenceLog j z.re) := by
      have h := Real.add_one_le_exp (P.referenceLog j z.re)
      linarith
    calc
      _ ≤ Real.exp (max c₀ cRate * P.referenceLog j z.re) +
          Real.exp (max c₀ cRate * P.referenceLog j z.re) :=
        add_le_add (Real.exp_le_exp.mpr harg₀) (Real.exp_le_exp.mpr hargRate)
      _ = 2 * Real.exp (max c₀ cRate * P.referenceLog j z.re) := by ring
      _ ≤ Real.exp (P.referenceLog j z.re) *
          Real.exp (max c₀ cRate * P.referenceLog j z.re) :=
        mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le
      _ = Real.exp ((max c₀ cRate + 1) * P.referenceLog j z.re) := by
        rw [← Real.exp_add]
        congr 1 <;> ring
  calc
    |fderiv ℝ (fun w => ((D sign j).logarithm j w).im) z 1| =
        |fderiv ℝ (fun w => (L w).im) z 1| := by rfl
    _ ≤ Real.exp (c₀ * P.referenceLog j z.re) +
        H.error.value z.re * P.rate j z.re := hbase
    _ ≤ Real.exp (c₀ * P.referenceLog j z.re) +
        Real.exp (cRate * P.referenceLog j z.re) := hsum
    _ ≤ Real.exp ((max c₀ cRate + 1) * P.referenceLog j z.re) := hsum_exp

end Hilbert16.Blueprint
