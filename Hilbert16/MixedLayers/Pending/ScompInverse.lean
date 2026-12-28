import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.VcompC
import Hilbert16.MixedLayers.Pending.VcompMul
import Hilbert16.MixedLayers.Pending.VcompTrunc
/-!
# Geometric series of a unit
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma invTaylor_coeff (a : ℂ) (ha : a ≠ 0) (j : ℕ) :
    iteratedDeriv j (fun z : ℂ => z⁻¹) a / (j.factorial : ℂ) =
      (-1 : ℂ)^j / a^(j+1) := by
  let u : ℂ →L[ℂ] ℂ := a⁻¹ • ContinuousLinearMap.id ℂ ℂ
  have hbase : HasFPowerSeriesAt (fun z : ℂ => (1 + z)⁻¹)
      (alternatingGeometricSeries ℂ ℂ) 0 :=
    (hasFPowerSeriesOnBall_inv_one_add ℂ ℂ).hasFPowerSeriesAt
  have hu0 : u 0 = 0 := by simp [u]
  have hbase' : HasFPowerSeriesAt (fun z : ℂ => (1 + z)⁻¹)
      (alternatingGeometricSeries ℂ ℂ) (u 0) := by rw [hu0]; exact hbase
  have hcomp := hbase'.compContinuousLinearMap (u := u) (x := 0)
  have hshift := hcomp.comp_sub a
  have hscaled := hshift.const_smul (c := a⁻¹)
  have hfun (z : ℂ) : a⁻¹ * (1 + a⁻¹ * (z - a))⁻¹ = z⁻¹ := by
    have hlin : 1 + a⁻¹ * (z - a) = a⁻¹ * z := by
      field_simp [ha]
      ring
    rw [hlin]
    by_cases hz : z = 0
    · simp [hz]
    · field_simp [ha, hz]
  have hTaylor0 : HasFPowerSeriesAt (fun z : ℂ => z⁻¹)
      (a⁻¹ • (alternatingGeometricSeries ℂ ℂ).compContinuousLinearMap u) (0 + a) := by
    apply hscaled.congr
    filter_upwards with z
    simpa [u, smul_eq_mul] using hfun z
  have hTaylor : HasFPowerSeriesAt (fun z : ℂ => z⁻¹)
      (a⁻¹ • (alternatingGeometricSeries ℂ ℂ).compContinuousLinearMap u) a := by
    simpa using hTaylor0
  rcases hTaylor with ⟨r, hball⟩
  have hderiv := hball.factorial_smul (1 : ℂ) j
  have hcoeff :
      (a⁻¹ • (alternatingGeometricSeries ℂ ℂ).compContinuousLinearMap u) j
          (fun _ => 1) = a⁻¹ * ((-1 : ℂ)^j * (a^j)⁻¹) := by
    change a⁻¹ •
        (FormalMultilinearSeries.compContinuousLinearMap (alternatingGeometricSeries ℂ ℂ)
          u j (fun _ => 1)) = _
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
    simp [alternatingGeometricSeries, u, smul_eq_mul, ha]
    ring
  rw [hcoeff] at hderiv
  have hderiv' :
      (j.factorial : ℂ) * (a⁻¹ * ((-1 : ℂ)^j * (a^j)⁻¹)) =
        iteratedDeriv j (fun z : ℂ => z⁻¹) a := by
    simpa only [nsmul_eq_mul, iteratedDeriv_eq_iteratedFDeriv] using hderiv
  have hfac : (j.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero j
  rw [← hderiv']
  field_simp [ha, hfac, pow_ne_zero _ ha]
  ring

private lemma geomSeries_mul_linear {n : ℕ} (a : ℂ) (ha : a ≠ 0) :
    (PowerSeries.mk (fun j : ℕ => MvPowerSeries.C ((-1 : ℂ)^j / a^(j+1))) :
        StateSeries n) *
      (PowerSeries.C (MvPowerSeries.C a) + PowerSeries.X) = 1 := by
  classical
  apply PowerSeries.ext
  intro m
  apply MvPowerSeries.ext
  intro d
  rw [mul_add, map_add, PowerSeries.coeff_mul_C]
  rw [← pow_one (PowerSeries.X : StateSeries n), PowerSeries.coeff_mul_X_pow']
  cases m with
  | zero =>
      by_cases hd : d = 0
      · subst d
        simp [PowerSeries.coeff_mk, PowerSeries.coeff_one]
        field_simp [ha]
      · simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
        rw [map_add]
        simp
        rw [MvPowerSeries.coeff_C_of_ne_zero hd]
        simp [MvPowerSeries.coeff_one, hd]
  | succ j =>
      by_cases hd : d = 0
      · subst d
        simp [PowerSeries.coeff_mk, PowerSeries.coeff_one]
        field_simp [ha]
        ring
      · simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
        rw [map_add]
        simp
        rw [MvPowerSeries.coeff_C_of_ne_zero hd,
          MvPowerSeries.coeff_C_of_ne_zero hd]
        simp

private lemma vcomp_linear {n : ℕ} (a : ℂ) {ψ : FastSeries n}
    (hψ : MvPowerSeries.constantCoeff ψ = 0) :
    vcomp (PowerSeries.C (MvPowerSeries.C a) + PowerSeries.X) ψ =
      MvPowerSeries.C a + ψ := by
  ext d
  let D := additiveFastDegree (⇑d) + 1
  have hD : additiveFastDegree (⇑d) ≤ D := by simp [D]
  rw [coeff_vcomp_of_le hψ hD]
  let A := MvPowerSeries.coeff d (MvPowerSeries.C a)
  let B := MvPowerSeries.coeff d ψ
  have hterm (m : ℕ) :
      MvPowerSeries.coeff d
          (PowerSeries.coeff m (PowerSeries.C (MvPowerSeries.C a) + PowerSeries.X) * ψ ^ m) =
        if m = 0 then A else if m = 1 then B else 0 := by
    cases m with
    | zero => simp [A]
    | succ m =>
      cases m with
      | zero => simp [B]
      | succ m => simp [PowerSeries.coeff_X]
  simp_rw [hterm]
  have hsplit (m : ℕ) :
      (if m = 0 then A else if m = 1 then B else 0) =
        (if m = 0 then A else 0) + (if m = 1 then B else 0) := by
    by_cases hm0 : m = 0
    · simp [hm0]
    · by_cases hm1 : m = 1 <;> simp [hm0, hm1]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [A, B, D]

/- Proof sketch. Put `s₀ = constantCoeff s ≠ 0`, `ψ = s - C s₀` (zero constant term). The
derivatives of `z ↦ z⁻¹` at `s₀` are `(-1)^j j! s₀^{-(j+1)}` (induction, `iteratedDeriv_succ`,
local equality on `{z ≠ 0}`), so the coefficients are `c j = (-1)^j / s₀^(j+1)`. Coefficientwise
at `d` (with `coeff_vcomp_of_le`, `D = deg d + 1`, and `coeff_mul` reading only indices `≤ d`):
`s * ∑_{j ≤ D} C (c j) ψ^j = (C s₀ + ψ) ∑_{j ≤ D} C (c j) ψ^j = 1 - C (-1/s₀)^(D+1)… ψ^(D+1)`
(telescoping, `Finset.sum_range_succ`), and `ψ^(D+1)` vanishes at `d`. -/
/-- A series with nonzero constant term times its reciprocal Taylor series is one. -/
theorem mul_scomp_inv {n : ℕ} {s : FastSeries n} (hs : MvPowerSeries.constantCoeff s ≠ 0) :
    s * scomp (fun j => iteratedDeriv j (fun z : ℂ => z⁻¹) (MvPowerSeries.constantCoeff s) /
        (j.factorial : ℂ)) (s - MvPowerSeries.C (MvPowerSeries.constantCoeff s)) = 1 := by
  let a := MvPowerSeries.constantCoeff s
  have ha : a ≠ 0 := hs
  let ψ := s - MvPowerSeries.C a
  have hψ : MvPowerSeries.constantCoeff ψ = 0 := by simp [ψ, a]
  let q : StateSeries n := PowerSeries.mk (fun j : ℕ =>
    MvPowerSeries.C ((-1 : ℂ)^j / a^(j+1)))
  let L : StateSeries n := PowerSeries.C (MvPowerSeries.C a) + PowerSeries.X
  have hcoeff : PowerSeries.mk (fun j : ℕ => MvPowerSeries.C
      (iteratedDeriv j (fun z : ℂ => z⁻¹) a / (j.factorial : ℂ))) = q := by
    apply PowerSeries.ext
    intro j
    simp only [PowerSeries.coeff_mk, q]
    exact congrArg MvPowerSeries.C (invTaylor_coeff a ha j)
  have hTaylor :
      scomp (fun j => iteratedDeriv j (fun z : ℂ => z⁻¹) a / (j.factorial : ℂ)) ψ =
        vcomp q ψ := by
    unfold scomp
    rw [hcoeff]
  have hgeom : q * L = 1 := geomSeries_mul_linear a ha
  have hL : vcomp L ψ = s := by
    rw [vcomp_linear a hψ]
    simp only [ψ]
    abel
  have hunit : vcomp q ψ * vcomp L ψ = 1 := by
    have hmul := vcomp_mul hψ q L
    have hcompOne : vcomp (1 : StateSeries n) ψ = 1 := by
      simpa using vcomp_C (1 : FastSeries n) ψ
    calc
      vcomp q ψ * vcomp L ψ = vcomp (q * L) ψ := hmul.symm
      _ = vcomp (1 : StateSeries n) ψ := by rw [hgeom]
      _ = 1 := hcompOne
  calc
    s * scomp (fun j => iteratedDeriv j (fun z : ℂ => z⁻¹) a / (j.factorial : ℂ)) ψ =
        vcomp q ψ * vcomp L ψ := by
      rw [← hTaylor, ← hL]
      ac_rfl
    _ = 1 := hunit

end Hilbert16.MixedLayers
