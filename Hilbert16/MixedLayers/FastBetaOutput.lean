import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.AgreeMul
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.ChargeSetsLower
import Hilbert16.MixedLayers.Pending.CompositionCongr
import Hilbert16.MixedLayers.Pending.CompositionSeries
import Hilbert16.MixedLayers.Pending.FastGraphSeries
import Hilbert16.MixedLayers.Pending.FastInputSeries
import Hilbert16.MixedLayers.Pending.FieldRowVanish
import Hilbert16.MixedLayers.Pending.ImbalanceAdditive
import Hilbert16.MixedLayers.Pending.JointProductSeries
import Hilbert16.MixedLayers.Pending.OperationSeries
import Hilbert16.MixedLayers.Pending.TaylorDeriv
import Hilbert16.MixedLayers.Pending.VcompAdd
import Hilbert16.MixedLayers.Pending.VcompC
import Hilbert16.MixedLayers.Pending.VcompChain
import Hilbert16.MixedLayers.Pending.VcompCongr
import Hilbert16.MixedLayers.Pending.VcompMul
import Hilbert16.MixedLayers.Pending.VcompX
/-!
# The detuning from the output side

In the joint charge ring the graph equation and the input equation give
`Δ (H₁(X, Y, φ)) = β - g_v(X, Y, φ)` by the chain rule. The left side has no
balanced coefficients, so the detuning constructed on the input side equals
the balanced part of `g_v(X, Y, φ)`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n : ℕ}

theorem vcomp_sub (f g : StateSeries n) (φ : FastSeries n) :
    vcomp (f - g) φ = vcomp f φ - vcomp g φ := by
  have := vcomp_add (f - g) g φ
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem constantCoeff_graphSer (S : MixedSpec) (x : MixedChartParameter S) :
    MvPowerSeries.constantCoeff (graphSer S x) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  simpa [graphSer, ser, MvPowerSeries.coeff_apply] using fastGraph_zero (S := S) x

/-- The state coefficients of the right side of the input equation. -/
theorem coeff_inputRhsSeries (S : MixedSpec) (x : MixedChartParameter S) (m : ℕ) :
    PowerSeries.coeff m
        (PowerSeries.C (MvPowerSeries.C x.1) * PowerSeries.X *
            PowerSeries.derivative (inputSer S x) +
          PowerSeries.C (betaSer S x) - PowerSeries.derivative (fieldSer S x.2.2) -
          fieldSer S x.2.2 * PowerSeries.derivative (inputSer S x)) =
      MvPowerSeries.C ((m : ℂ) * x.1) * PowerSeries.coeff m (inputSer S x) +
        ((if m = 0 then betaSer S x else 0) -
          MvPowerSeries.C ((m : ℂ) + 1) * PowerSeries.coeff (m + 1) (fieldSer S x.2.2) -
          PowerSeries.coeff m (fieldSer S x.2.2 * PowerSeries.derivative (inputSer S x))) := by
  simp only [map_add, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C,
    PowerSeries.coeff_derivative]
  rcases m with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [Nat.succ_ne_zero, if_false, map_mul, map_natCast, map_add, map_one,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Chain-rule identity `Δ (H₁(φ)) = β - g_v(φ)` in the joint charge ring. -/
theorem fastInput_chain (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N ρ) :
    AgreeOn (leftSet S N ∩ rightSet S N)
      (wderiv (imbW S) (vcomp (inputSer S x) (graphSer S x)))
      (betaSer S x - vcomp (PowerSeries.derivative (fieldSer S x.2.2)) (graphSer S x)) := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  have hJ : IsLowerSet (leftSet S N ∩ rightSet S N) := hO.inter hI
  have hφ0 := constantCoeff_graphSer S x
  set φ := graphSer S x
  set Hs := inputSer S x
  set g := fieldSer S x.2.2
  set c := x.1
  have hw : IsAddWeight (imbW S) := mixedChartImbalance_isAddWeight S
  -- chain rule
  rw [wderiv_vcomp hw hφ0 Hs]
  -- the input equation, substituted at the graph
  have hin : AgreeOn (leftSet S N ∩ rightSet S N) (vcomp (vwderiv (imbW S) Hs) φ)
      (vcomp (PowerSeries.C (MvPowerSeries.C c) * PowerSeries.X * PowerSeries.derivative Hs +
          PowerSeries.C (betaSer S x) - PowerSeries.derivative g - g * PowerSeries.derivative Hs)
        φ) := by
    refine AgreeOn.vcomp hJ (fun m => ?_) (AgreeOn.refl _ _)
    rw [coeff_inputRhsSeries S x m]
    have hm := (fastInput_series S h x hx m).mono
      (J := leftSet S N ∩ rightSet S N) Set.inter_subset_right
    have hm' := hm.add (AgreeOn.refl (leftSet S N ∩ rightSet S N)
      (MvPowerSeries.C ((m : ℂ) * c) * PowerSeries.coeff m Hs))
    simp only [vwderiv, PowerSeries.coeff_mk]
    refine AgreeOn.trans (AgreeOn.of_eq ?_) (hm'.trans (AgreeOn.of_eq ?_))
    · ring
    · ring
  -- the graph equation
  have hgr : AgreeOn (leftSet S N ∩ rightSet S N) (wderiv (imbW S) φ)
      (vcomp g φ - MvPowerSeries.C c * φ) := by
    have h1 := ((fastGraph_series S h x hx).mono
      (J := leftSet S N ∩ rightSet S N) Set.inter_subset_left).sub
      (AgreeOn.refl (leftSet S N ∩ rightSet S N) (MvPowerSeries.C c * φ))
    exact AgreeOn.trans (AgreeOn.of_eq (by ring)) h1
  have hsum := hin.add ((AgreeOn.refl _ (vcomp (PowerSeries.derivative Hs) φ)).mul hJ hgr)
  refine hsum.trans (AgreeOn.of_eq ?_)
  rw [vcomp_sub, vcomp_sub, vcomp_add, vcomp_mul hφ0, vcomp_mul hφ0, vcomp_mul hφ0,
    vcomp_C, vcomp_C, vcomp_X hφ0]
  ring

/-- In the joint ring `Δ (H₁(X, Y, φ)) = β - b`; its balanced projection
identifies the detuning from the input side with `Π g_v(X, Y, φ)`.
Source: `08-mixed.tex:871–877`. -/
theorem fastBeta_output (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) (μ : MixedFastIndex S) (x : MixedChartParameter S)
    (hx : x ∈ fastBaseDomain S N ρ) (hA : mixedChartLeftCharge S μ < N)
    (hbal : mixedChartImbalance S μ = 0) :
    leftTrunc S N (fastBeta S) μ x =
      mixedStateComposition S (fun ν v => deriv (mixedChartField S x.2.2 ν) v)
        (fun ν => leftTrunc S N (fastGraph S) ν x) μ := by
  have hB : mixedChartRightCharge S μ < N := by
    have : mixedChartRightCharge S μ = mixedChartLeftCharge S μ := by
      have := hbal
      unfold mixedChartImbalance at this
      linarith
    rw [this]
    exact hA
  have hchain := fastInput_chain S h x hx μ ⟨hA, hB⟩
  rw [cf_wderiv] at hchain
  have himb : imbW S μ = 0 := by simp [imbW, hbal]
  rw [himb, zero_mul] at hchain
  have hβ : cf (betaSer S x) μ =
      cf (vcomp (PowerSeries.derivative (fieldSer S x.2.2)) (graphSer S x)) μ := by
    have := hchain
    simp only [cf, map_sub] at this
    simp only [cf]
    linear_combination -this
  rw [leftTrunc_of_lt hA]
  have hηball : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hx.2.2.2 hρ
  -- replace the field and the restricted graph
  rw [mixedStateComposition_congr S (F' := fun ν v => deriv (fastField S x.2.2 ν) v)
      (φ' := fun ν => fastGraph S ν x) (fun κ _ j => ?_) (fun ν hν => ?_)]
  · rw [mixedStateComposition_eq_cf S _ (φ := fun ν => fastGraph S ν x) (fastGraph_zero x),
      taylorSeries_deriv]
    simpa [betaSer, cf_ser, fieldSer, graphSer] using hβ
  · by_cases hκ : κ = 0
    · subst hκ
      have h0 : (fun v => deriv (fastField S x.2.2 0) v) = fun _ => (0 : ℂ) := by
        funext v
        simp [fastField]
      rw [h0, ← iteratedDeriv_succ']
      rw [mixedChartField_zero_row S h hηball (j + 1)]
      simp
    · simp [fastField, hκ]
  · have hAν := lt_of_le_of_lt (mixedChartCharge_mono S h hν).1 hA
    rw [leftTrunc_of_lt hAν]

/-- The state derivative of the field along the universal graph as a series substitution. -/
theorem fastDerivComposition_series (S : MixedSpec) (h : S.damped = true)
    (x : MixedChartParameter S)
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) (μ : MixedFastIndex S) :
    fastDerivComposition S x μ =
      cf (vcomp (PowerSeries.derivative (fieldSer S x.2.2)) (graphSer S x)) μ := by
  unfold fastDerivComposition
  rw [mixedStateComposition_congr S (F' := fun ν v => deriv (fastField S x.2.2 ν) v)
      (φ' := fun ν => fastGraph S ν x) (fun κ _ j => ?_) (fun ν _ => rfl)]
  · rw [mixedStateComposition_eq_cf S _ (φ := fun ν => fastGraph S ν x) (fastGraph_zero x),
      taylorSeries_deriv]
    rfl
  · by_cases hκ : κ = 0
    · subst hκ
      have h0 : (fun v => deriv (fastField S x.2.2 0) v) = fun _ => (0 : ℂ) := by
        funext v
        simp [fastField]
      rw [h0, ← iteratedDeriv_succ', mixedChartField_zero_row S h hη (j + 1)]
      simp
    · simp [fastField, hκ]

end Hilbert16.MixedLayers
