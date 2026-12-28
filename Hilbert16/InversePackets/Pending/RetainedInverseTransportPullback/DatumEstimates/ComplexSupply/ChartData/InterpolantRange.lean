import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBump
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.AdmittedTrials
/-! # The real segment and compact range of finite-bump interpolants -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped Topology

variable {q : ℕ} {r : Space q} {Q : OrdinaryInterpolationRequest q r}

private theorem selected_size (scheme : OrdinaryInterpolationScheme Q)
    (D : OrdinaryInterpolationDatum Q) (bump : ℝ) (positive : 0 < bump)
    (I : LowerJetInterpolant Q D scheme.scale bump scheme.constant) :
    ∃ coeff0 : ℕ → Space q,
      (∀ z, I.test.value z = iFun D scheme.scale bump coeff0 I.evenCorrection I.oddCorrection z) ∧
      iSize Q coeff0 I.evenCorrection I.oddCorrection ≤
        ((Q.matchOrder + 2 : ℕ) : ℝ) * scheme.constant * interpolationAmplitude D bump := by
  have hjet : 0 ≤ interpolationJetSize D := by
    unfold interpolationJetSize
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hpartial : 0 ≤ bump * ‖D.jet 0 - r‖ + interpolationJetSize D :=
    add_nonneg (mul_nonneg positive.le (norm_nonneg _)) hjet
  have hheight : 0 ≤ (1 + Q.targetError) *
      |D.height| ^ (Q.errorOrder - Q.lowerOrder - 2) :=
    mul_nonneg (by linarith [Q.targetError_nonnegative]) (by positivity)
  have hA : 0 ≤ interpolationAmplitude D bump := by
    unfold interpolationAmplitude
    linarith [hpartial, hheight]
  have hM : 0 ≤ scheme.constant * interpolationAmplitude D bump :=
    mul_nonneg scheme.constant_positive.le hA
  have hpartial_le : bump * ‖D.jet 0 - r‖ + interpolationJetSize D ≤
      interpolationAmplitude D bump := by
    unfold interpolationAmplitude
    linarith [hheight]
  have hheight_le : (1 + Q.targetError) *
      |D.height| ^ (Q.errorOrder - Q.lowerOrder - 2) ≤
      interpolationAmplitude D bump := by
    unfold interpolationAmplitude
    linarith [hpartial]
  let coeff0 : ℕ → Space q := fun a => if a = 0 then 0 else I.coefficient a
  have hcoeff0 (a : ℕ) : coeff0 a = if a = 0 then 0 else I.coefficient a := rfl
  have hzero : ‖coeff0 0‖ = 0 := by rw [hcoeff0]; simp
  have hpos_eq (a : ℕ) (ha : a ≠ 0) : coeff0 a = I.coefficient a := by
    simp [hcoeff0, ha]
  have hcoeff (a : ℕ) (ha : 0 < a) (haN : a ≤ Q.matchOrder) :
      ‖coeff0 a‖ ≤ scheme.constant * interpolationAmplitude D bump := by
    rw [hpos_eq a (Nat.ne_of_gt ha)]
    exact (I.coefficient_bound a ha haN).trans
      (mul_le_mul_of_nonneg_left hpartial_le scheme.constant_positive.le)
  have hsum : ∑ a ∈ Finset.range (Q.matchOrder + 1), ‖coeff0 a‖ ≤
      (Q.matchOrder : ℝ) * (scheme.constant * interpolationAmplitude D bump) := by
    rw [Finset.sum_range_succ', hzero, add_zero]
    refine (Finset.sum_le_card_nsmul (Finset.range Q.matchOrder)
      (fun a => ‖coeff0 (a + 1)‖)
      (scheme.constant * interpolationAmplitude D bump) ?_).trans ?_
    · intro a ha
      exact hcoeff (a + 1) (Nat.succ_pos a) (by
        have := Finset.mem_range.mp ha
        omega)
    · rw [Finset.card_range, nsmul_eq_mul]
  have hcorr : ‖I.evenCorrection‖ + ‖I.oddCorrection‖ ≤
      scheme.constant * interpolationAmplitude D bump := by
    refine I.correction_bound.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hheight_le scheme.constant_positive.le
  have hsize : iSize Q coeff0 I.evenCorrection I.oddCorrection ≤
      ((Q.matchOrder + 2 : ℕ) : ℝ) * scheme.constant *
        interpolationAmplitude D bump := by
    unfold iSize
    rw [add_assoc]
    calc (∑ a ∈ Finset.range (Q.matchOrder + 1), ‖coeff0 a‖) +
          (‖I.evenCorrection‖ + ‖I.oddCorrection‖)
        ≤ (Q.matchOrder : ℝ) * (scheme.constant * interpolationAmplitude D bump) +
            scheme.constant * interpolationAmplitude D bump := add_le_add hsum hcorr
      _ = ((Q.matchOrder : ℝ) + 1) *
            (scheme.constant * interpolationAmplitude D bump) := by ring
      _ ≤ ((Q.matchOrder + 2 : ℕ) : ℝ) *
            (scheme.constant * interpolationAmplitude D bump) := by
          refine mul_le_mul_of_nonneg_right ?_ hM
          push_cast
          linarith
      _ = ((Q.matchOrder + 2 : ℕ) : ℝ) * scheme.constant *
            interpolationAmplitude D bump := by ring
  have hinit (z : ℂ) (j : Fin q) :
      interpolationInitial D scheme.scale bump coeff0 z j =
        interpolationInitial D scheme.scale bump I.coefficient z j := by
    simp only [interpolationInitial]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a = 0
    · simp [ha]
    · rw [hpos_eq a ha]
  refine ⟨coeff0, ?_, hsize⟩
  intro z
  funext j
  rw [I.formula]
  unfold iFun
  rw [hinit]

/-- At every real argument the same selected function is close to a point
of the real segment from the germ to the prescribed zeroth jet. The error
is proportional to the non-value interpolation amplitude.
Source: 04-calculus.tex:711–727,765–783. -/
theorem selectedInterpolant_real_segment (scheme : OrdinaryInterpolationScheme Q)
    (D : OrdinaryInterpolationDatum Q) (bump : ℝ) (positive : 0 < bump)
    (bounded : bump ≤ scheme.scale)
    (I : LowerJetInterpolant Q D scheme.scale bump scheme.constant) (u : ℝ) :
    ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      ‖I.test.value u - (fun j => ((r j + t * (D.jet 0 j - r j) : ℝ) : ℂ))‖ ≤
        ((Q.matchOrder + 2 : ℕ) : ℝ) * scheme.constant * interpolationAmplitude D bump := by
  obtain ⟨coeff0, hval, hsize⟩ := selected_size scheme D bump positive I
  let t := bumpR bump (u - D.anchor)
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    dsimp [t, bumpR]
    constructor
    · linarith [Real.tanh_sq_lt_one (bump * (u - D.anchor))]
    · linarith [sq_nonneg (Real.tanh (bump * (u - D.anchor)))]
  have hb : ‖bumpC bump ((u : ℂ) - D.anchor)‖ ≤ 1 := by
    rw [← Complex.ofReal_sub, bumpC_ofReal, Complex.norm_real, Real.norm_eq_abs]
    change |t| ≤ 1
    rw [abs_of_nonneg ht.1]; exact ht.2
  refine ⟨t, ht, ?_⟩
  have hn : 0 ≤ ((Q.matchOrder + 2 : ℕ) : ℝ) * scheme.constant *
      interpolationAmplitude D bump := (iSize_nonneg Q coeff0 _ _).trans hsize
  apply (pi_norm_le_iff_of_nonneg hn).2
  intro j
  change ‖I.test.value u j - _‖ ≤ _
  rw [hval]
  have h := norm_iFun_sub_le D positive.le bounded coeff0 I.evenCorrection I.oddCorrection j
    (z := (u : ℂ)) (by simp only [Complex.ofReal_im, abs_zero, mul_zero]; positivity)
  have heq : (r j : ℂ) + bumpC bump ((u : ℂ) - D.anchor) *
      ((D.jet 0 j - r j : ℝ) : ℂ) = ((r j + t * (D.jet 0 j - r j) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, bumpC_ofReal]
    push_cast
    rfl
  rw [heq] at h
  exact (h.trans (mul_le_mul_of_nonneg_right hb (iSize_nonneg Q coeff0 _ _))).trans
    (by simpa using hsize)

/-- The same segment controls the full strip, with a common finite
constant. The vertical drift is bounded by the supplied first complex
path derivative, and does not require a common return time.
Source: 04-calculus.tex:751–786. -/
theorem selectedInterpolant_strip_segment (scheme : OrdinaryInterpolationScheme Q)
    (D : OrdinaryInterpolationDatum Q) (bump : ℝ) (positive : 0 < bump)
    (bounded : bump ≤ scheme.scale)
    (I : LowerJetInterpolant Q D scheme.scale bump scheme.constant)
    (z : ℂ) (inside : z ∈ interpolationStrip Q.width) (height : |z.im| ≤ 1) :
    ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      ‖I.test.value z - (fun j => ((r j + t * (D.jet 0 j - r j) : ℝ) : ℂ))‖ ≤
        ((Q.matchOrder + 3 : ℕ) : ℝ) * scheme.constant * interpolationAmplitude D bump := by
  have hamp : 0 ≤ scheme.constant * interpolationAmplitude D bump := by
    have hn : 0 ≤ interpolationAmplitude D bump := by
      unfold interpolationAmplitude interpolationJetSize
      have he := Q.targetError_nonnegative
      exact add_nonneg (add_nonneg (mul_nonneg positive.le (norm_nonneg _))
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)) (by positivity)
    exact mul_nonneg scheme.constant_positive.le hn
  have hc : Convex ℝ (interpolationStrip Q.width) := by
    convert (convex_Ioo (-Q.width) Q.width).linear_preimage Complex.imCLM.toLinearMap using 1
    ext w
    simp [interpolationStrip, abs_lt]
  have hu : ((z.re : ℝ) : ℂ) ∈ interpolationStrip Q.width := by
    simpa [interpolationStrip] using Q.width_positive
  have hdrift : ‖I.test.value z - I.test.value z.re‖ ≤
      scheme.constant * interpolationAmplitude D bump := by
    apply (pi_norm_le_iff_of_nonneg hamp).2
    intro j
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℂ) (f := fun w => I.test.value w j)
      (fun w hw => differentiableAt_pi.mp (I.test.holomorphic w (I.domain.symm ▸ hw)).differentiableAt j)
      (fun w hw => by
        simpa only [complexPathJet, Function.iterate_one] using
          I.derivative_bound 1 (by omega) (by omega) j w hw)
      hc hu inside
    have hn : ‖z - (z.re : ℂ)‖ = |z.im| := by
      rw [show z - (z.re : ℂ) = Complex.I * (z.im : ℂ) by
        apply Complex.ext <;> simp]
      simp
    change ‖I.test.value z j - I.test.value z.re j‖ ≤ _
    exact h.trans (by rw [hn]; exact mul_le_of_le_one_right hamp height)
  obtain ⟨t, ht, hreal⟩ := selectedInterpolant_real_segment scheme D bump positive bounded I z.re
  refine ⟨t, ht, ?_⟩
  calc
    _ ≤ ‖I.test.value z - I.test.value z.re‖ +
        ‖I.test.value z.re - (fun j => ((r j + t * (D.jet 0 j - r j) : ℝ) : ℂ))‖ :=
      by rw [show I.test.value z - _ = (I.test.value z - I.test.value z.re) +
          (I.test.value z.re - (fun j => ((r j + t * (D.jet 0 j - r j) : ℝ) : ℂ))) by abel]
         exact norm_add_le _ _
    _ ≤ scheme.constant * interpolationAmplitude D bump +
        ((Q.matchOrder + 2 : ℕ) : ℝ) * scheme.constant * interpolationAmplitude D bump :=
      add_le_add hdrift hreal
    _ = _ := by push_cast; ring

end Hilbert16.InversePackets.DatumEstimates
