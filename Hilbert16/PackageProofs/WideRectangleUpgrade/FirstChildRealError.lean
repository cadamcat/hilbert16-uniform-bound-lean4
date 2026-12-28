import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceRatios.FirstChildRealTaylor
import Hilbert16.PackageProofs.SourceRatios.QuadraticBackground
import Hilbert16.PackageProofs.WideRectangleUpgrade.DerivativeBudgets
import Hilbert16.PackageProofs.WideRectangleUpgrade.RetainedScaleTaylor
/-!
The actual retained-scale Taylor bound keeps the first child's own rate
in the dependent real-log error. The original positive depth supplies the
background Taylor order; the common constant retains its jet contribution.
Source: 03-separation.tex:988–997.
-/

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Set Hilbert16.Blueprint
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A common threshold controls every dependent real error using the
first retained child's rate and the actual background contribution. -/
theorem exists_band_first_child_real_error_threshold
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (j r child : Fin m) (z : ℂ), j ≤ p → p ≤ child →
        r ∉ Set.range F.freeNode → (∀ l, l < child → F.coefficient r l = 0) →
        z ∈ ((A.test i).geometry.room sign j).domain → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) →
        |(((A.test i).geometry.determination sign j).logarithm r z).re -
            (A.test i).path.referenceLog r z.re| ≤
          6 * retainedTaylorConstant A * z.im ^ 2 *
            (A.test i).path.rate r z.re * (A.test i).path.rate child z.re +
          (R.taylorOrder + 2 : ℝ) * A.commonBound * |z.im| := by
  obtain ⟨taylor, hbase, hrates, htaylor⟩ := exists_retained_band_quadratic_taylor_threshold Q base
  obtain ⟨far, htaylorReady, hbudget⟩ := exists_dependent_derivative_budget_threshold taylor
  refine ⟨far, fun i u h => hbase i u (htaylorReady i u h), ?_⟩
  intro i sign hp j r child z hjp hpchild hr hbefore hz hready hmargin hheight
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hreadyTaylor := htaylorReady i z.re hready
  have hfirst := hbudget i r z.re hu hready hr
  have hsecond : (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
      (A.test i).path.rate l z.re ^ 2) ≤
      6 * (A.test i).path.rate r z.re * (A.test i).path.rate child z.re := by
    simpa only [pow_one] using
      Hilbert16.PackageProofs.SourceRatios.dependent_rate_power_sum_le_first_child hu hbefore hfirst 1
  have hrateP : 0 < (A.test i).path.rate p z.re :=
    zero_lt_one.trans_le (hrates i z.re hreadyTaylor p)
  have hv : |z.im| ≤ 1 := by
    apply hheight.trans
    apply (div_le_one (mul_pos (by norm_num : (0 : ℝ) < 32) hrateP)).mpr
    linarith only [hrates i z.re hreadyTaylor p]
  have horder : 1 ≤ R.taylorOrder := (by norm_num : 1 ≤ 2).trans (Q.taylor_order hp)
  have hbg := Hilbert16.PackageProofs.SourceRatios.abs_band_background_re_sub_reference_le
    horder i sign j r hz hv
  have hbackground : |(((A.test i).geometry.determination sign j).background z r).re -
      (A.test i).path.referenceBackground z.re r| ≤
      (R.taylorOrder + 2 : ℝ) * A.commonBound * |z.im| := by
    have hsq : z.im ^ 2 ≤ |z.im| := by
      nlinarith only [mul_le_mul_of_nonneg_right hv (abs_nonneg z.im), sq_abs z.im]
    have hpay := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (by positivity : (0 : ℝ) ≤ R.taylorOrder + 1) A.commonBound_positive.le)
    have hextra := mul_nonneg A.commonBound_positive.le (abs_nonneg z.im)
    nlinarith only [hbg, hpay, hextra]
  have hscales (l : Fin m) (hl : child ≤ l) :
      ‖((A.test i).geometry.determination sign j).scale l z -
        ((A.test i).path.scale l z.re : ℂ) - Complex.I * (z.im : ℂ) *
          (((A.test i).path.scale l z.re * (A.test i).path.rate l z.re : ℝ) : ℂ)‖ ≤
        retainedTaylorConstant A * z.im ^ 2 * (A.test i).path.scale l z.re *
          (A.test i).path.rate l z.re ^ 2 +
        0 * |z.im| * (A.test i).path.scale l z.re * (A.test i).path.rate l z.re := by
    simpa only [zero_mul, add_zero] using
      htaylor i sign j l hp z hjp (hpchild.trans hl) hz hreadyTaylor hmargin hheight
  have hreal := Hilbert16.PackageProofs.SourceRatios.abs_band_dependent_log_real_error_le_of_scale_bounds
    hr hz hbefore hbackground hscales
  simp only [zero_mul, zero_add, add_zero] at hreal
  have hquadratic := mul_le_mul_of_nonneg_left hsecond
    (mul_nonneg (retainedTaylorConstant_positive (A := A)).le (sq_nonneg z.im))
  exact hreal.trans (by nlinarith only [hquadratic])

end Hilbert16.PackageProofs.WideRectangleUpgrade
