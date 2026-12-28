import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastInverseSlopeDisk
import Hilbert16.MixedLayers.FastInverseSlopeNormal
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.FastEndpointDataOfNormal
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.Weighted.Pending.FastEndpointDisk
import Hilbert16.MixedLayers.Weighted.Pending.InverseSlopeDiskGevrey
import Hilbert16.MixedLayers.Weighted.Pending.InverseSlopeDiskNormal
/-!
# Gevrey-1 bounds of the endpoint inverse-slope coefficients
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/- Proved from the disk data of the endpoint factors (`fastEndpointFactor_disk`, the coefficient part of
`lem:mixed-fast-gevrey`, `08-mixed.tex:1073–1137`): Cauchy estimates on disks of radius `c / (deg + 1)` give the rate
`6 / c` (`InverseSlopeDisk.gevrey`), and `exp (1/3) ≤ 3/2` turns the disk summability into the stated one.
Interface remark: `fastEndpointOrdinaryRoom` is centred at `S.stateCenter`, while the presentation values evaluate at
the coefficient point's state with `‖v‖ < 2 κ.state`; reconcile when consuming this in `fastValue_analytic_wide`. -/
/-- The inverse-slope coefficients of the endpoint factors satisfy Gevrey-1 bounds `K₁^q q!` at a rate independent of the
charge and of the balanced degree, times holomorphic majorants summable jointly over the endpoint pair (against the doubled
damped amplitude) and the balanced degree against any balanced radius `R ≥ 1`. Source: `08-mixed.tex:1073–1137,1166–1183`. -/
theorem fastEndpoint_gevrey {S : MixedSpec} (h : S.damped = true) (G : MixedTreeCoefficients S)
    (Φ : MixedFastChartLibrary S) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (degree : ℕ) (R : ℝ), 1 ≤ R →
      ∃ maj : (MixedFastIndex S × MixedFastIndex S) → ℕ → ℝ,
      (∀ μ ell, 0 ≤ maj μ ell) ∧
      Summable (fun z : (MixedFastIndex S × MixedFastIndex S) × ℕ =>
        maj z.1 z.2 * (2 * (mixedDampedSize G Φ).amplitude) ^
          (additiveFastDegree z.1.1 + additiveFastDegree z.1.2) * R ^ z.2) ∧
      ∀ (ell q : ℕ) (μ : MixedFastIndex S × MixedFastIndex S),
        AnalyticOnNhd ℂ (fastEndpointInfinityCoefficient S degree ell q μ)
          (fastEndpointOrdinaryRoom S (2 * (mixedDampedSize G Φ).inputRadius)
            (2 * (mixedDampedSize G Φ).parameterRadius)) ∧
        ∀ y ∈ fastEndpointOrdinaryRoom S (2 * (mixedDampedSize G Φ).inputRadius)
            (2 * (mixedDampedSize G Φ).parameterRadius),
          ‖fastEndpointInfinityCoefficient S degree ell q μ y‖ ≤ K₁ ^ q * (q.factorial : ℝ) * maj μ ell := by
  classical
  obtain ⟨c, hc, hdisk⟩ := fastEndpointFactor_disk h G Φ
  set Z := mixedDampedSize G Φ with hZ
  have hE : 0 < 2 * Z.amplitude := mul_pos two_pos Z.amplitude_positive
  have hv : 0 < 2 * Z.inputRadius := mul_pos two_pos Z.input_positive
  have heta : 0 < 2 * Z.parameterRadius := mul_pos two_pos Z.parameter_positive
  have he3 : Real.exp (1 / 3) ≤ 3 / 2 := by
    have h1 : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 < 3 / 2 * (3 / 2) * (3 / 2) := lt_trans Real.exp_one_lt_three (by norm_num)
    by_contra hcon
    push_neg at hcon
    have h3 : (3 / 2 : ℝ) ^ 3 < Real.exp (1 / 3) ^ 3 := by gcongr
    rw [h1] at h3
    nlinarith
  refine ⟨6 / c, by positivity, fun degree R hR => ?_⟩
  obtain ⟨A, hA, hsum⟩ := hdisk degree R hR
  have hA0 : ∀ μ ell, 0 ≤ A μ ell := fun μ ell => (hA ell).1 μ
  refine ⟨fun μ ell => A μ ell * Real.exp ((((additiveFastDegree μ.1 + additiveFastDegree μ.2 : ℕ) : ℝ) + 1) / 3),
    fun μ ell => mul_nonneg (hA0 μ ell) (Real.exp_pos _).le, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun z => by
        have := hA0 z.1 z.2
        have : (0 : ℝ) ≤ R := by linarith
        positivity) (fun z => ?_) (hsum.mul_left (Real.exp (1 / 3)))
    set D := additiveFastDegree z.1.1 + additiveFastDegree z.1.2
    have hsplit : Real.exp ((((D : ℕ) : ℝ) + 1) / 3) = Real.exp (1 / 3) * Real.exp (1 / 3) ^ D := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hR0 : (0 : ℝ) ≤ R ^ z.2 := pow_nonneg (by linarith) _
    have hpow : (Real.exp (1 / 3) * (2 * Z.amplitude)) ^ D ≤ (3 / 2 * (2 * Z.amplitude)) ^ D :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he3 hE.le) _
    have hA1 := hA0 z.1 z.2
    calc A z.1 z.2 * Real.exp ((((D : ℕ) : ℝ) + 1) / 3) * (2 * Z.amplitude) ^ D * R ^ z.2
        = Real.exp (1 / 3) * (A z.1 z.2 * (Real.exp (1 / 3) * (2 * Z.amplitude)) ^ D * R ^ z.2) := by
          rw [hsplit, mul_pow]; ring
      _ ≤ Real.exp (1 / 3) * (A z.1 z.2 * (3 / 2 * (2 * Z.amplitude)) ^ D * R ^ z.2) := by
          gcongr
  · intro ell q μ
    have hN := InverseSlopeDisk.normal hc hE.le (hA ell)
    obtain ⟨Dt⟩ := fastEndpointCoefficientData_of_normal S degree ell q _ _ _ hE hv heta hN
    refine ⟨Dt.analytic μ, fun y hy => ?_⟩
    have hg := InverseSlopeDisk.gevrey hc (hA ell) q μ y hy
    exact hg

end Hilbert16.MixedLayers
