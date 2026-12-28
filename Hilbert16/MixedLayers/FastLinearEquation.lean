import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastBetaOutput
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.AgreeMul
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.ChargeSetsLower
import Hilbert16.MixedLayers.Pending.CompositionCongr
import Hilbert16.MixedLayers.Pending.FastFiberOneSeries
import Hilbert16.MixedLayers.Pending.FastInputSeries
import Hilbert16.MixedLayers.Pending.FastSeedSeries
import Hilbert16.MixedLayers.Pending.ImbalanceAdditive
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Pending.WderivExp
import Hilbert16.MixedLayers.Pending.WderivMul
/-!
# The linear fiber equation

`t₁ = exp (Δ⁻¹ (b - β)) ρ` with a balanced factor `ρ`. Since the balanced
part of `b - β` vanishes in the output ring, `Δ t₁ = (b - β) t₁` there.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem ser_ext {n : ℕ} {s t : FastSeries n} (h : ∀ μ, cf s μ = cf t μ) : s = t := by
  ext d
  have := h (⇑d)
  simpa [cf, Finsupp.equivFunOnFinite_symm_coe] using this

theorem wderiv_balancedReciprocal (S : MixedSpec) (x : MixedChartParameter S) :
    wderiv (imbW S) (ser (fastBalancedReciprocal S x)) = 0 := by
  apply ser_ext
  intro μ
  rw [cf_wderiv, cf_ser]
  by_cases hμ : mixedChartImbalance S μ = 0
  · simp [imbW, hμ, cf]
  · simp [fastBalancedReciprocal, hμ, cf]

/-- The restricted derivative composition is the universal one in the output quotient. -/
theorem derivComposition_leftTrunc (S : MixedSpec) (h : S.damped = true) {N : ℕ}
    (x : MixedChartParameter S) {ν : MixedFastIndex S} (hν : mixedChartLeftCharge S ν < N) :
    mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
        (fun κ => leftTrunc S N (fastGraph S) κ x) ν = fastDerivComposition S x ν := by
  unfold fastDerivComposition
  refine mixedStateComposition_congr S (fun _ _ _ => rfl) (fun κ hκ => ?_)
  rw [leftTrunc_of_lt (lt_of_le_of_lt (mixedChartCharge_mono S h hκ).1 hν)]

/-- In the output ring the logarithm of the seed has derivative `b - β`. -/
theorem fastLinearLog_wderiv (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N ρ) :
    AgreeOn (leftSet S N) (wderiv (imbW S) (ser (fastLinearLog S x)))
      (ser (fastDerivComposition S x) - betaSer S x) := by
  intro ν hν
  rw [cf_wderiv, cf_ser]
  simp only [cf, map_sub]
  change _ = cf (ser (fastDerivComposition S x)) ν - cf (betaSer S x) ν
  rw [cf_ser, betaSer, cf_ser]
  by_cases hb : mixedChartImbalance S ν = 0
  · have hout := fastBeta_output S h hρ ν x hx hν hb
    rw [leftTrunc_of_lt hν, derivComposition_leftTrunc S h x hν] at hout
    simp [imbW, hb, fastLinearLog, hout]
  · simp only [imbW, fastLinearLog, hb, if_false]
    have : (mixedChartImbalance S ν : ℂ) ≠ 0 := by exact_mod_cast hb
    field_simp

theorem constantCoeff_linearLog (S : MixedSpec) (x : MixedChartParameter S) :
    MvPowerSeries.constantCoeff (ser (fastLinearLog S x)) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [ser, MvPowerSeries.coeff_apply, fastLinearLog, mixedChartImbalance_zero]

/-- Series form of `Δ t₁ = (b - β) t₁` in the output ring. -/
theorem fastFiberOne_wderiv (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N ρ) :
    AgreeOn (leftSet S N) (wderiv (imbW S) (ser (fun μ => fastFiberOne S μ x)))
      ((ser (fastDerivComposition S x) - betaSer S x) * ser (fun μ => fastFiberOne S μ x)) := by
  obtain ⟨hO, -⟩ := chargeSets_isLowerSet S h N
  have hw : IsAddWeight (imbW S) := mixedChartImbalance_isAddWeight S
  have hL : AgreeOn (leftSet S N) (wderiv (imbW S) (ser (fastLinearLog S x)))
      (ser (fastDerivComposition S x) - betaSer S x) :=
    fastLinearLog_wderiv S h hρ x hx
  have hL0 := constantCoeff_linearLog S x
  rw [fastFiberOne_ser, wderiv_mul hw, wderiv_balancedReciprocal, fastLinearSeed_ser,
    wderiv_expSeries hw hL0, mul_zero, add_zero]
  have := ((AgreeOn.refl (leftSet S N)
    (scomp (fun j => 1 / (j.factorial : ℂ)) (ser (fastLinearLog S x)))).mul hO hL).mul hO
    (AgreeOn.refl (leftSet S N) (ser (fastBalancedReciprocal S x)))
  refine this.trans (AgreeOn.of_eq ?_)
  ring

/-- The normalized linear fiber satisfies `Δ t₁ = (b - β) t₁` in the output ring.
Source: `08-mixed.tex:815–822,877–884`. -/
theorem fastLinear_equation (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) (μ : MixedFastIndex S) (x : MixedChartParameter S)
    (hx : x ∈ fastBaseDomain S N ρ) (hA : mixedChartLeftCharge S μ < N) :
    (mixedChartImbalance S μ : ℂ) * leftTrunc S N (fastFiber S 1) μ x =
      mixedCoefficientProduct (fun ν => mixedStateComposition S
        (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
          (fun κ => leftTrunc S N (fastGraph S) κ x) ν - leftTrunc S N (fastBeta S) ν x)
        (fun ν => leftTrunc S N (fastFiber S 1) ν x) μ := by
  obtain ⟨hO, -⟩ := chargeSets_isLowerSet S h N
  set t := ser (fun μ => fastFiberOne S μ x) with ht
  set bβ := ser (fastDerivComposition S x) - betaSer S x with hbβ
  have hmain : AgreeOn (leftSet S N) (wderiv (imbW S) t) (bβ * t) :=
    fastFiberOne_wderiv S h hρ x hx
  rw [mixedCoefficientProduct_eq_cf, leftTrunc_of_lt hA, fastFiber_one]
  have hl := hmain μ hA
  rw [cf_wderiv, ht, cf_ser] at hl
  rw [show (mixedChartImbalance S μ : ℂ) = imbW S μ from rfl, hl]
  refine ((AgreeOn.mul hO (s' := bβ) (t' := t) (fun ν hν => ?_) (fun ν hν => ?_)) μ hA).symm
  · rw [cf_ser, hbβ]
    simp only [cf, map_sub]
    change _ = cf (ser (fastDerivComposition S x)) ν - cf (betaSer S x) ν
    rw [cf_ser, betaSer, cf_ser, derivComposition_leftTrunc S h x hν, leftTrunc_of_lt hν]
  · rw [cf_ser, ht, cf_ser, leftTrunc_of_lt hν]

end Hilbert16.MixedLayers
