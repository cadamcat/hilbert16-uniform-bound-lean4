import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceRatios.FirstChildRealTaylor
import Hilbert16.PackageProofs.SourceRatios.PointBandTaylor
import Hilbert16.PackageProofs.SourceRatios.PointLeadingRates
import Hilbert16.PackageProofs.SourceRatios.QuadraticBackground
/-!
# Pointwise quadratic real logarithm estimate

Source: 03-separation.tex:640–655,959–1001.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Pointwise second-order real estimate for a dependent logarithm whose
leading child is the owning index: no first-order real error remains. -/
theorem dependent_log_re_quadratic_point (Q : CoupledQuantitativeControl G)
    (htaylor : 1 ≤ R.taylorOrder) {i : ι} {sign : Bool} {j r σ : Fin m} (hjσ : j ≤ σ)
    (hr : r ∉ Set.range F.freeNode) (hbefore : ∀ l, l < σ → F.coefficient r l = 0)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (herrorNear : ∀ v ∈ Icc (z.re - 1) (z.re + 1), (A.test i).geometry.commonStart < v →
      (A.test i).geometry.error.value v ≤ 1)
    (hmargin : (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re)
    (hheight : |z.im| ≤ 1 / (32 * (A.test i).path.rate σ z.re))
    {δ : ℝ} (hδ : 0 < δ) (hcoeff : ∀ r child, 0 < F.coefficient r child →
      δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2)
    (hlog : ∀ l, 2 * A.commonBound * (∑ j, Q.epsilon j) + 2 ≤
      (A.test i).path.referenceLog l z.re)
    (hspeed : ∀ l, 1 + 4 * A.commonBound * (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|) ≤
      (A.test i).path.rate l z.re)
    (hgap : ∀ c l : Fin m, c < l → -Real.log δ ≤
      (A.test i).path.referenceLog c z.re - (A.test i).path.referenceLog l z.re) :
    |(((A.test i).geometry.determination sign j).logarithm r z).re -
        (A.test i).path.referenceLog r z.re| ≤
      6 * ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2 + (R.taylorOrder + 1) * A.commonBound)) *
          z.im ^ 2 * (A.test i).path.rate r z.re * (A.test i).path.rate σ z.re +
        (R.taylorOrder + 1 : ℝ) * A.commonBound * z.im ^ 2 := by
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  set K := (8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2 + (R.taylorOrder + 1) * A.commonBound)
    with hKdef
  have hK : 0 ≤ K := by have := A.commonBound_positive; positivity
  have hscale := band_scale_quadratic_point Q htaylor hjσ hz herrorNear hmargin hheight hδ hcoeff
    hlog hspeed hgap
  have hrate1 (l : Fin m) : 1 ≤ (A.test i).path.rate l z.re := by
    have := hspeed l
    have : 0 ≤ 4 * A.commonBound * (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|) := by
      have := A.commonBound_positive
      have : 0 ≤ ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹| :=
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
      positivity
    linarith
  have hv1 : |z.im| ≤ 1 := by
    have hle : 1 / (32 * (A.test i).path.rate σ z.re) ≤ 1 := by
      rw [div_le_one (by have := hrate1 σ; positivity)]
      linarith [hrate1 σ]
    linarith
  have hbg := abs_band_background_re_sub_reference_le htaylor i sign j r hz hv1
  have h := abs_band_dependent_log_real_error_le_of_scale_bounds (K := K) (ε := 0) hr hz hbefore
    hbg (fun l hl => by
      have := hscale l hl
      simpa only [zero_mul, add_zero] using this)
  have hbudget := dependent_derivative_budget_point hu hr hδ hcoeff
    (fun l => by
      have := hlog l
      have : 0 ≤ 2 * A.commonBound * (∑ j, Q.epsilon j) := by
        have := A.commonBound_positive
        have : 0 ≤ ∑ j, Q.epsilon j := Finset.sum_nonneg fun l _ => (Q.epsilon_positive l).le
        positivity
      linarith)
    (fun l => by linarith [hspeed l]) hgap
  have hpow := dependent_rate_power_sum_le_first_child hu hbefore hbudget 1
  simp only [zero_mul, zero_add, add_zero] at h
  have hpow' : (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
      (A.test i).path.rate l z.re ^ 2) ≤
      6 * (A.test i).path.rate r z.re * (A.test i).path.rate σ z.re := by
    simpa only [pow_one] using hpow
  have hm := mul_le_mul_of_nonneg_left hpow' (mul_nonneg hK (sq_nonneg z.im))
  calc _ ≤ K * z.im ^ 2 * (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
        (A.test i).path.rate l z.re ^ 2) + (R.taylorOrder + 1 : ℝ) * A.commonBound * z.im ^ 2 := h
    _ ≤ _ := by nlinarith

end Hilbert16.PackageProofs.SourceRatios
