import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterArguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterArgumentsZero
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterSlowRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.ResonantVanish
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.ZetaDivision
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The resonant logarithm of the slope primitive carries the profile ratio -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The logarithmic coefficient of order `0` of the formal slope primitive at the outer formal arguments is `ζ 0`
times an analytic function of the small and bounded arguments.
The function vanishes at `ζ 0 = 0` (`outerArguments_zero`, `slopeResonant_vanish`) and is divided by `ζ 0`
(`exists_zeta_division`). Direct argument. `g (ζ, w) := ((P.formal 1 _ _).polynomial 0 1 0 (outerArguments S ζ y)).coeff 1` is analytic on
`ball 0 (8 r) ×ˢ room` (`FormalSlowPrimitives.analytic`, `outerArguments_slopeRoom`, `P.formal_profile`,
`outerArguments_analytic`). It vanishes at `ζ 0 = 0`: there `U' = 1`, the negative profiles and the correction are `0`
(`d |e| ≥ 1`, `d ≥ 1`), so `X` lies on the positive-profile slice; by `FormalSlowPrimitives.canonical` with `j = 0` and word
degree `0`, the profile Taylor coefficient of order `μ` of `X ↦ (polynomial 0 1 0 X).coeff 1` is `[r·μ = 0]` times that of the
slope coefficient `A.formal.coefficient .slope 0` (`rationalResonanceInverse`: `c ≠ 0` gives log degree `0`, `c = 0` gives
`zeroConstantPrimitive`); on the positive slice only `μ` supported on positive slots enter, and `r·μ > 0` unless `μ = 0`, where
the coefficient is `additiveAFormalStateSlope` at zero profiles, `0` by `S.zero_profiles` (the field vanishes identically in `v`).
So all Taylor coefficients of the restriction to the slice vanish and it is `0` (power series on the polydisc). Then
`h (ζ, w) := ∫_0^1 ∂_{ζ 0} g (t ζ 0, ζ 1, …, w) dt` (or the `dslope` in `ζ 0`) is analytic and `g = ζ 0 · h`; bounded on the
smaller polydisc of radius `6 r` by Cauchy estimates. Source: `06-additive.tex:813–822,1079–1089`. -/
theorem exists_slope_resonant_factor {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∃ (h : (Fin 5 → ℂ) → ComplexSpace a → ℂ) (M : ℝ), 0 < M ∧
      AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => h p.1 p.2)
        (Metric.ball 0 (8 * r) ×ˢ room) ∧
      (∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (6 * r), ∀ w ∈ room, ‖h ζ w‖ ≤ M) ∧
      ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room,
        ((P.formal 1 (fun _ => .slope) (fun _ => 0)).polynomial 0 1 0
            (outerArguments S ζ (additiveAComplexBoundedCLM C w))).coeff 1 = ζ 0 * h ζ w := by
  intro d r room
  set B := P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => (0 : ℚ)) with hBdef
  have hr : 0 < r := by
    show 0 < additiveAChargeRadius (additiveASlowDenominator S)
    unfold additiveAChargeRadius; positivity
  have hroom := outerArguments_slopeRoom P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  have hBp := P.formal_profile 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => (0 : ℚ))
  have hBq := P.formal_parameter 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => (0 : ℚ))
  have hPp := P.profileRadius_positive
  have hPq := P.parameterRadius_positive
  have hin : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room,
      ‖fun i : Fin (S.slow.count + 1) =>
          outerArguments S ζ (additiveAComplexBoundedCLM C w) (Fin.castAdd S.ordinaryDimension i)‖ <
        B.profileRadius ∧
      ‖(fun i : Fin S.ordinaryDimension =>
          outerArguments S ζ (additiveAComplexBoundedCLM C w) (Fin.natAdd (S.slow.count + 1) i)) -
        (A.formal.series (fun _ : Fin 1 => AdditiveASlowEntry.slope)
          (fun _ => (0 : ℚ))).parameterCenter‖ < B.parameterRadius := by
    intro ζ hζ w hw
    obtain ⟨h1, h2⟩ := hroom ζ hζ w hw
    exact ⟨by linarith, by
      show _ < _
      have : ‖(fun i : Fin S.ordinaryDimension =>
          outerArguments S ζ (additiveAComplexBoundedCLM C w) (Fin.natAdd (S.slow.count + 1) i)) -
            complexify S.parameterCenter‖ < 4 * (P.parameterRadius / 2) := h2
      exact lt_of_lt_of_le this (by linarith)⟩
  set g : (Fin 5 → ℂ) → ComplexSpace a → ℂ := fun ζ w =>
    (B.polynomial 0 1 0 (outerArguments S ζ (additiveAComplexBoundedCLM C w))).coeff 1 with hgdef
  have hg : AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => g p.1 p.2)
      (Metric.ball 0 (8 * r) ×ˢ room) := by
    intro p hp
    have harg := (outerArguments_analytic (κ := κ) P hc' hcc C).2.1 p hp
    exact AnalyticAt.comp (g := fun x => (B.polynomial 0 1 0 x).coeff 1)
      (f := fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        outerArguments S p.1 (additiveAComplexBoundedCLM C p.2))
      (B.analytic 0 1 0 1 (Nat.zero_le 1) le_rfl _ (hin p.1 hp.1 p.2 hp.2)) harg
  have hbd : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room, ‖g ζ w‖ ≤ B.constant := by
    intro ζ hζ w hw
    obtain ⟨h1, h2⟩ := hin ζ hζ w hw
    have hgev := B.gevrey 0 1 0 _ (Nat.zero_le 1) le_rfl h1 h2
    simp only [Nat.sub_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one] at hgev
    refine le_trans ?_ hgev
    exact Finset.single_le_sum (f := fun l => ‖(B.polynomial 0 1 0
      (outerArguments S ζ (additiveAComplexBoundedCLM C w))).coeff l‖)
      (fun l _ => norm_nonneg _) (Finset.mem_range.mpr (by norm_num))
  have hzero : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room, ζ 0 = 0 → g ζ w = 0 := by
    intro ζ hζ w hw h0
    exact slopeResonant_vanish P _ (hroom ζ hζ w hw)
      (fun i hi => outerArguments_zero ζ h0 _ i hi)
  obtain ⟨h, M, hM, hh_an, hh_bd, hh⟩ :=
    exists_zeta_division (U := room) (by positivity : (0 : ℝ) < 6 * r) (by linarith) g hg hbd hzero
  exact ⟨h, M, hM, hh_an, hh_bd, hh⟩

end Hilbert16.AdditiveA
