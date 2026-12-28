import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastHomologicalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Source: `08-mixed.tex:836–850,1084–1092`.

Split state degree0, whose multiplier is0. Otherwise use the supplied hdivisor and the common h radius to obtain a nonzero denominator. The map x -> (x.h,x.eta) is continuous complex linear and maps the product room into ball0(rho) x U, so compose hf m with it. Multiply by the analytic rational multiplier and the state monomial. No derivative of f or convergence claim is needed here.
Constants: f may depend on h; one common rho for all positive m; hdivisor explicit for independent dependency checking. -/
theorem stateJointHomologicalTerm_analytic (S : MixedSpec)
    (a : ℂ) (rho rv : ℝ) (U : Set (ComplexSpace S.ordinaryDimension))
    (hrho : 0 < rho) (hsep : ‖a‖ * rho ≤ 1 / 2)
    (hdivisor : ∀ (h : ℂ) (m : ℕ), 1 ≤ m → ‖a * h‖ ≤ (m : ℝ) / 2 →
      a * h - (m : ℂ) ≠ 0 ∧ ‖h / (a * h - (m : ℂ))‖ ≤ 2 * ‖h‖ / (m : ℝ))
    (f : ℕ → (ℂ × ComplexSpace S.ordinaryDimension) → ℂ)
    (hf : ∀ m, AnalyticOnNhd ℂ (f m) (Metric.ball (0 : ℂ) rho ×ˢ U)) (m : ℕ) :
    AnalyticOnNhd ℂ (stateJointHomologicalTerm S a f m) (stateHomologicalRoom S rho rv U) := by
  by_cases hm : m = 0
  · subst m
    change AnalyticOnNhd ℂ
      (fun x : StateHomologicalPoint S =>
        stateHomologicalMultiplier a 0 x.1 * f 0 (x.1, x.2.2) * x.2.1 ^ 0)
      (stateHomologicalRoom S rho rv U)
    simpa [stateHomologicalMultiplier] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ
        (fun _ : StateHomologicalPoint S => (0 : ℂ)) (stateHomologicalRoom S rho rv U))
  · have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    let B : Set ℂ := Metric.ball (0 : ℂ) rho
    let D : Set (StateHomologicalPoint S) := stateHomologicalRoom S rho rv U
    have hden : AnalyticOnNhd ℂ (fun h : ℂ => a * h - (m : ℂ)) B := by
      exact (analyticOnNhd_const.mul analyticOnNhd_id).sub analyticOnNhd_const
    have hden_ne : ∀ h ∈ B, a * h - (m : ℂ) ≠ 0 := by
      intro h hh
      have hh_norm : ‖h‖ < rho := by
        simpa [B, Metric.mem_ball, dist_eq_norm] using hh
      have hbound : ‖a * h‖ ≤ (m : ℝ) / 2 := by
        calc
          ‖a * h‖ = ‖a‖ * ‖h‖ := norm_mul _ _
          _ ≤ ‖a‖ * rho := mul_le_mul_of_nonneg_left hh_norm.le (norm_nonneg _)
          _ ≤ 1 / 2 := hsep
          _ ≤ (m : ℝ) / 2 := by
            have hmreal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'
            nlinarith
      exact (hdivisor h m hm' hbound).1
    have hquot : AnalyticOnNhd ℂ
        (fun h : ℂ => h / (a * h - (m : ℂ))) B :=
      analyticOnNhd_id.div hden hden_ne
    have hfst : AnalyticOnNhd ℂ (fun x : StateHomologicalPoint S => x.1) D := by
      exact (ContinuousLinearMap.fst ℂ ℂ (ℂ × ComplexSpace S.ordinaryDimension)).analyticOnNhd D
    have heta : AnalyticOnNhd ℂ (fun x : StateHomologicalPoint S => x.2.2) D := by
      let π₁ : StateHomologicalPoint S →L[ℂ]
          ℂ × ComplexSpace S.ordinaryDimension :=
        ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace S.ordinaryDimension)
      let π₂ : (ℂ × ComplexSpace S.ordinaryDimension) →L[ℂ]
          ComplexSpace S.ordinaryDimension :=
        ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)
      change AnalyticOnNhd ℂ (fun x => (π₂.comp π₁) x) D
      exact (π₂.comp π₁).analyticOnNhd D
    have hpair : AnalyticOnNhd ℂ
        (fun x : StateHomologicalPoint S => (x.1, x.2.2)) D := hfst.prod heta
    have hfst_maps : Set.MapsTo (fun x : StateHomologicalPoint S => x.1) D B := by
      intro x hx
      exact hx.1
    have hpair_maps : Set.MapsTo
        (fun x : StateHomologicalPoint S => (x.1, x.2.2)) D (B ×ˢ U) := by
      intro x hx
      exact ⟨hx.1, hx.2.2⟩
    have hstate : AnalyticOnNhd ℂ (fun x : StateHomologicalPoint S => x.2.1) D := by
      let π₁ : StateHomologicalPoint S →L[ℂ]
          ℂ × ComplexSpace S.ordinaryDimension :=
        ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace S.ordinaryDimension)
      let π₂ : (ℂ × ComplexSpace S.ordinaryDimension) →L[ℂ] ℂ :=
        ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)
      change AnalyticOnNhd ℂ (fun x => (π₂.comp π₁) x) D
      exact (π₂.comp π₁).analyticOnNhd D
    have hmult : AnalyticOnNhd ℂ
        (fun x : StateHomologicalPoint S => x.1 / (a * x.1 - (m : ℂ))) D :=
      hquot.comp hfst hfst_maps
    have hinput : AnalyticOnNhd ℂ
        (fun x : StateHomologicalPoint S => f m (x.1, x.2.2)) D :=
      (hf m).comp hpair hpair_maps
    have hpower : AnalyticOnNhd ℂ
        (fun x : StateHomologicalPoint S => x.2.1 ^ m) D := hstate.pow m
    change AnalyticOnNhd ℂ
      (fun x : StateHomologicalPoint S =>
        stateHomologicalMultiplier a m x.1 * f m (x.1, x.2.2) * x.2.1 ^ m)
      (stateHomologicalRoom S rho rv U)
    simpa [D, stateJointHomologicalTerm, stateHomologicalMultiplier, hm] using
      (hmult.mul hinput).mul hpower

end Hilbert16.MixedLayers
