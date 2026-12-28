import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceRatios.PointFreeTaylor
import Hilbert16.PackageProofs.SourceRatios.PointLeadingRates
import Hilbert16.PackageProofs.SourceRatios.QuadraticBackground
import Hilbert16.PackageProofs.SourceRatios.RawTaylorInduction
/-!
# Pointwise quadratic band scale estimate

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

/-- Pointwise quadratic Taylor estimate for every retained band scale at or
below an owning index, with no first-order term when the Taylor order is at
least one. -/
theorem band_scale_quadratic_point (Q : CoupledQuantitativeControl G)
    (htaylor : 1 ≤ R.taylorOrder) {i : ι} {sign : Bool} {j owner : Fin m} (hj : j ≤ owner)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (herrorNear : ∀ v ∈ Icc (z.re - 1) (z.re + 1), (A.test i).geometry.commonStart < v →
      (A.test i).geometry.error.value v ≤ 1)
    (hmargin : (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re)
    (hheight : |z.im| ≤ 1 / (32 * (A.test i).path.rate owner z.re))
    {δ : ℝ} (hδ : 0 < δ) (hcoeff : ∀ r child, 0 < F.coefficient r child →
      δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2)
    (hlog : ∀ l, 2 * A.commonBound * (∑ j, Q.epsilon j) + 2 ≤
      (A.test i).path.referenceLog l z.re)
    (hspeed : ∀ l, 1 + 4 * A.commonBound * (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|) ≤
      (A.test i).path.rate l z.re)
    (hgap : ∀ c l : Fin m, c < l → -Real.log δ ≤
      (A.test i).path.referenceLog c z.re - (A.test i).path.referenceLog l z.re) :
    ∀ r : Fin m, owner ≤ r →
      ‖((A.test i).geometry.determination sign j).scale r z - ((A.test i).path.scale r z.re : ℂ) -
        Complex.I * (z.im : ℂ) *
          (((A.test i).path.scale r z.re * (A.test i).path.rate r z.re : ℝ) : ℂ)‖ ≤
        ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2 + (R.taylorOrder + 1) * A.commonBound)) *
          z.im ^ 2 * (A.test i).path.scale r z.re * (A.test i).path.rate r z.re ^ 2 := by
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hA := A.commonBound_positive
  have hepsSum : 0 ≤ ∑ j, Q.epsilon j := Finset.sum_nonneg fun l _ => (Q.epsilon_positive l).le
  have hKinv : 0 ≤ ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹| :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hrate1 (l : Fin m) : 1 ≤ (A.test i).path.rate l z.re := by
    have := hspeed l
    have : 0 ≤ 4 * A.commonBound * (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|) := by
      positivity
    linarith
  have hratePos (l : Fin m) : 0 < (A.test i).path.rate l z.re := zero_lt_one.trans_le (hrate1 l)
  have horder (l : Fin m) (hl : owner ≤ l) :
      (A.test i).path.rate l z.re ≤ (A.test i).path.rate owner z.re := by
    rcases eq_or_lt_of_le hl with heq | hlt
    · rw [heq]
    · exact ((A.test i).geometry.real_rate_order sign j owner l z.re hz.1 hlt).le
  have hownHeight (l : Fin m) (hl : owner ≤ l) :
      |z.im| ≤ 1 / (32 * (A.test i).path.rate l z.re) :=
    hheight.trans (one_div_le_one_div_of_le (mul_pos (by norm_num) (hratePos l))
      (by linarith only [horder l hl]))
  have hv1 : |z.im| ≤ 1 := by
    have := hownHeight owner le_rfl
    have hle : 1 / (32 * (A.test i).path.rate owner z.re) ≤ 1 := by
      rw [div_le_one (by have := hratePos owner; positivity)]
      linarith [hrate1 owner]
    linarith
  have hunitHeight (l : Fin m) (hl : owner ≤ l) : |z.im * (A.test i).path.rate l z.re| ≤ 1 := by
    rw [abs_mul, abs_of_pos (hratePos l)]
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 32) (hratePos l))).mp (hownHeight l hl)
    nlinarith only [h, mul_nonneg (abs_nonneg z.im) (hratePos l).le]
  have hownMargin (l : Fin m) :
      (A.test i).geometry.commonStart + 1 / (32 * (A.test i).path.rate l z.re) < z.re := by
    have hfloor := mul_le_mul_of_nonneg_left
      (path_rate_ge_exp_of_common_start (A.test i).geometry l hu) (Real.exp_pos (-z.re)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hfloor
    have hinv : 1 / (32 * (A.test i).path.rate l z.re) ≤ Real.exp (-z.re) / 32 := by
      apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 32) (hratePos l))).mpr
      nlinarith only [hfloor]
    linarith only [hinv, hmargin]
  have herror0 : (A.test i).geometry.error.value z.re ≤ 1 :=
    herrorNear z.re ⟨by linarith, by linarith⟩ hu
  set δb : ℝ := (R.taylorOrder + 1 : ℝ) * A.commonBound * |z.im| with hδb
  have hδb0 : 0 ≤ δb := by positivity
  have hfree (t : Fin k) (ht : owner ≤ F.freeNode t) :=
    free_exp_quadratic_taylor_point Q t hu (hownMargin _) herrorNear (hlog _) (hrate1 _)
      (hownHeight _ ht)
  have hbudget (r : Fin m) (_ : owner ≤ r) (hr : r ∉ Set.range F.freeNode) :=
    dependent_derivative_budget_point hu hr hδ hcoeff
      (fun l => by have := hlog l; have : 0 ≤ 2 * A.commonBound * (∑ j, Q.epsilon j) := by positivity
                   linarith)
      (fun l => by linarith [hspeed l]) hgap
  have hbackground (r : Fin m) (_ : owner ≤ r) :
      ‖((A.test i).geometry.determination sign j).background z r -
        ((A.test i).path.referenceBackground z.re r : ℂ) - Complex.I * (z.im : ℂ) *
          ((deriv (fun u : ℝ => (A.test i).path.referenceBackground u r) z.re : ℝ) : ℂ)‖ ≤
        δb * |z.im| * (A.test i).path.rate r z.re := by
    have h := norm_band_background_quadratic_remainder_le htaylor i sign j r hz hv1
    have heq : δb * |z.im| * (A.test i).path.rate r z.re =
        (R.taylorOrder + 1 : ℝ) * A.commonBound * z.im ^ 2 * (A.test i).path.rate r z.re := by
      rw [hδb, ← sq_abs]; ring
    rw [heq]
    have hc : 0 ≤ (R.taylorOrder + 1 : ℝ) * A.commonBound * z.im ^ 2 := by positivity
    nlinarith [hrate1 r]
  have hmain := norm_band_scale_linear_remainder_le_of_free_bounds hj hz herror0 hunitHeight
    (K₀ := 2048 * Real.exp 2) (by nlinarith [Real.add_one_le_exp (2 : ℝ)]) hδb0 hfree hbudget
    hbackground
  intro r hr
  have h := hmain r hr
  have hc : (0 : ℝ) ≤ (8 * (1 + Real.exp 1)) ^ m := by positivity
  have hS := (Real.exp_pos ((A.test i).path.referenceLog r z.re)).le
  have hterm : ((8 * (1 + Real.exp 1)) ^ m * δb) * |z.im| * (A.test i).path.scale r z.re *
      (A.test i).path.rate r z.re ≤
      ((8 * (1 + Real.exp 1)) ^ m * ((R.taylorOrder + 1 : ℝ) * A.commonBound)) * z.im ^ 2 *
        (A.test i).path.scale r z.re * (A.test i).path.rate r z.re ^ 2 := by
    have heq : ((8 * (1 + Real.exp 1)) ^ m * δb) * |z.im| * (A.test i).path.scale r z.re *
        (A.test i).path.rate r z.re =
        ((8 * (1 + Real.exp 1)) ^ m * ((R.taylorOrder + 1 : ℝ) * A.commonBound)) * z.im ^ 2 *
          (A.test i).path.scale r z.re * (A.test i).path.rate r z.re := by
      rw [hδb, ← sq_abs]; ring
    rw [heq]
    have hnn : 0 ≤ ((8 * (1 + Real.exp 1)) ^ m * ((R.taylorOrder + 1 : ℝ) * A.commonBound)) *
        z.im ^ 2 * (A.test i).path.scale r z.re := by
      unfold FreePath.scale; positivity
    have h1 := hrate1 r
    have : (A.test i).path.rate r z.re ≤ (A.test i).path.rate r z.re ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this hnn
  calc _ ≤ _ := h
    _ ≤ ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)) * z.im ^ 2 *
          (A.test i).path.scale r z.re * (A.test i).path.rate r z.re ^ 2 +
        ((8 * (1 + Real.exp 1)) ^ m * ((R.taylorOrder + 1 : ℝ) * A.commonBound)) * z.im ^ 2 *
          (A.test i).path.scale r z.re * (A.test i).path.rate r z.re ^ 2 := by linarith
    _ = _ := by ring

end Hilbert16.PackageProofs.SourceRatios
