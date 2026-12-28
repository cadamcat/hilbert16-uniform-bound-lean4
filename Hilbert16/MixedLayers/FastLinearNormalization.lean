import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastBetaOutput
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.AgreeMul
import Hilbert16.MixedLayers.Pending.AnalyticCongr
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.ChargeSetsLower
import Hilbert16.MixedLayers.Pending.CompositionCongr
import Hilbert16.MixedLayers.Pending.CompositionSeries
import Hilbert16.MixedLayers.Pending.FastFiberOneSeries
import Hilbert16.MixedLayers.Pending.FastSeedSeries
import Hilbert16.MixedLayers.Pending.FastUnitConstants
import Hilbert16.MixedLayers.Pending.ImbalanceAdditive
import Hilbert16.MixedLayers.Pending.InputUnitTaylor
import Hilbert16.MixedLayers.Pending.OperationSeries
import Hilbert16.MixedLayers.Pending.PderivExp
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Pending.ScompInverse
import Hilbert16.MixedLayers.Pending.ToStateMul
import Hilbert16.MixedLayers.Pending.ToStatePderiv
import Hilbert16.MixedLayers.Pending.ToStateWderiv
import Hilbert16.MixedLayers.Pending.VcompChain
import Hilbert16.MixedLayers.Pending.VcompCongr
import Hilbert16.MixedLayers.Pending.VcompMul
import Hilbert16.MixedLayers.Pending.WderivExp
import Hilbert16.MixedLayers.Pending.WderivMul
/-!
# The balanced normalization of the linear fiber

In the joint ring `Δ (Ψ(φ) t₁⁰) = Ψ(φ) (β - b) t₁⁰ + Ψ(φ) t₁⁰ (b - β) = 0`, so
`Ψ(φ) t₁⁰` and its reciprocal are balanced there. Multiplying the seed by the
balanced part of the reciprocal therefore gives `Ψ(φ) t₁ = 1`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n : ℕ}

theorem frontWeight_isAddWeight {w : (Fin n → ℕ) → ℂ} (hw : IsAddWeight w) :
    IsAddWeight (frontWeight w) := by
  intro μ ν
  simp only [frontWeight]
  exact hw _ _

theorem toState_ser (a : (Fin (n + 1) → ℕ) → ℂ) : toState (ser a) = jser a := by
  simp [toState, cf_ser]

theorem cf_one (μ : Fin n → ℕ) : cf (1 : FastSeries n) μ = if μ = 0 then 1 else 0 := by
  classical
  unfold cf
  rw [MvPowerSeries.coeff_one]
  by_cases h0 : μ = 0
  · subst h0
    have e : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
      ext i
      simp
    simp [e]
  · rw [if_neg h0, if_neg]
    intro he
    apply h0
    funext i
    have := congrArg (fun d : Fin n →₀ ℕ => d i) he
    simpa using this

theorem jointFront_append (S : MixedSpec) (κ : MixedFastIndex S) (m : ℕ) :
    jointFront S (Fin.append κ (fun _ : Fin 1 => m)) = κ := by
  funext i
  simp [jointFront, Fin.append_left]

theorem jointLast_append (S : MixedSpec) (κ : MixedFastIndex S) (m : ℕ) :
    jointLast S (Fin.append κ (fun _ : Fin 1 => m)) = m := by
  unfold jointLast
  rw [show Fin.last (S.left.count + S.right.count) =
    Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1) from rfl, Fin.append_right]

theorem inputSer_eq_toState (S : MixedSpec) (x : MixedChartParameter S) :
    inputSer S x = toState (ser (jointInputArray S x)) := by
  rw [toState_ser]
  ext m d
  simp [inputSer, jser, jointInputArray, jointFront_append, jointLast_append, ser]

theorem constantCoeff_jointInputArray (S : MixedSpec) (x : MixedChartParameter S) :
    MvPowerSeries.constantCoeff (ser (jointInputArray S x)) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [ser, MvPowerSeries.coeff_apply, Finsupp.coe_zero, jointInputArray]
  have h0 : jointFront S 0 = 0 := rfl
  rw [h0, fastInputCoeff_zero]

/-- The input unit is the exponential of the input logarithm for the layer derivation. -/
theorem vwderiv_inputUnitSer (S : MixedSpec) (x : MixedChartParameter S) :
    vwderiv (imbW S) (inputUnitSer S x) = inputUnitSer S x * vwderiv (imbW S) (inputSer S x) := by
  have hw : IsAddWeight (frontWeight (imbW S)) :=
    frontWeight_isAddWeight (mixedChartImbalance_isAddWeight S)
  rw [inputUnitSer, ← toState_wderiv,
    show (expCoeff : ℕ → ℂ) = fun j => 1 / (j.factorial : ℂ) from rfl,
    wderiv_expSeries hw (constantCoeff_jointInputArray S x),
    toState_mul, toState_wderiv, ← inputSer_eq_toState]

/-- The input unit is the exponential of the input logarithm for the state derivative. -/
theorem derivative_inputUnitSer (S : MixedSpec) (x : MixedChartParameter S) :
    PowerSeries.derivative (inputUnitSer S x) =
      inputUnitSer S x * PowerSeries.derivative (inputSer S x) := by
  rw [inputUnitSer, ← toState_pderiv, pderiv_expSeries _ (constantCoeff_jointInputArray S x),
    toState_mul, toState_pderiv, ← inputSer_eq_toState]

/-- `Δ (Ψ(φ)) = Ψ(φ) Δ (H₁(φ))`. -/
theorem wderiv_inputUnit_vcomp (S : MixedSpec) (x : MixedChartParameter S) :
    wderiv (imbW S) (vcomp (inputUnitSer S x) (graphSer S x)) =
      vcomp (inputUnitSer S x) (graphSer S x) *
        wderiv (imbW S) (vcomp (inputSer S x) (graphSer S x)) := by
  have hw : IsAddWeight (imbW S) := mixedChartImbalance_isAddWeight S
  have hφ0 := constantCoeff_graphSer S x
  rw [wderiv_vcomp hw hφ0, wderiv_vcomp hw hφ0, vwderiv_inputUnitSer, derivative_inputUnitSer,
    vcomp_mul hφ0, vcomp_mul hφ0]
  ring

/-- The universal input unit along the graph agrees with the series substitution in
the joint ring. -/
theorem inputGraph_agree (S : MixedSpec) (h : S.damped = true) (R : FastChartRoom S) {N : ℕ}
    (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius)) :
    AgreeOn (leftSet S N ∩ rightSet S N) (ser (fastInputGraph S x))
      (vcomp (inputUnitSer S x) (graphSer S x)) := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  intro μ hμ
  rw [cf_ser, fastInputGraph, mixedStateComposition_eq_cf S _ (φ := fun ν => fastGraph S ν x)
    (fastGraph_zero x)]
  refine AgreeOn.vcomp (hO.inter hI) (fun j => ?_) (AgreeOn.refl _ _) μ hμ
  intro κ hκ
  rw [taylorSeries, PowerSeries.coeff_mk, cf_ser]
  exact inputUnit_taylor S h R x hx κ hκ.2 j

/-- The linear defect `Ψ(φ) t₁⁰` agrees with its series form in the joint ring. -/
theorem linearDefect_agree (S : MixedSpec) (h : S.damped = true) (R : FastChartRoom S) {N : ℕ}
    (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius)) :
    AgreeOn (leftSet S N ∩ rightSet S N) (ser (fastLinearDefect S x))
      (vcomp (inputUnitSer S x) (graphSer S x) * ser (fastLinearSeed S x)) := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  intro μ hμ
  rw [cf_ser, fastLinearDefect, mixedCoefficientProduct_eq_cf]
  exact (AgreeOn.mul (hO.inter hI) (inputGraph_agree S h R x hx) (AgreeOn.refl _ _)) μ hμ

/-- `Δ (Ψ(φ) t₁⁰) = 0` in the joint ring. -/
theorem wderiv_linearDefect (S : MixedSpec) (h : S.damped = true) (R : FastChartRoom S) {N : ℕ}
    (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius)) :
    AgreeOn (leftSet S N ∩ rightSet S N)
      (wderiv (imbW S) (vcomp (inputUnitSer S x) (graphSer S x) * ser (fastLinearSeed S x))) 0 := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  have hJ := hO.inter hI
  have hw : IsAddWeight (imbW S) := mixedChartImbalance_isAddWeight S
  have hρ := R.four_parameter_le
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hx.2.2.2 hρ
  have hb : ser (fastDerivComposition S x) =
      vcomp (PowerSeries.derivative (fieldSer S x.2.2)) (graphSer S x) :=
    ser_ext fun μ => by rw [cf_ser, fastDerivComposition_series S h x hη μ]
  have hchain := fastInput_chain S h x hx
  have hlog := (fastLinearLog_wderiv S h hρ x hx).mono (J := leftSet S N ∩ rightSet S N)
    Set.inter_subset_left
  rw [hb] at hlog
  rw [wderiv_mul hw, wderiv_inputUnit_vcomp, fastLinearSeed_ser,
    wderiv_expSeries hw (constantCoeff_linearLog S x)]
  have h1 := ((AgreeOn.refl _ (vcomp (inputUnitSer S x) (graphSer S x))).mul hJ hchain).mul hJ
    (AgreeOn.refl _ (scomp (fun j => 1 / (j.factorial : ℂ)) (ser (fastLinearLog S x))))
  have h2 := (AgreeOn.refl _ (vcomp (inputUnitSer S x) (graphSer S x) *
    scomp (fun j => 1 / (j.factorial : ℂ)) (ser (fastLinearLog S x)))).mul hJ hlog
  refine (AgreeOn.of_eq (by ring)).trans ((h1.add h2).trans (AgreeOn.of_eq ?_))
  ring

theorem IsAddWeight.zero {w : (Fin n → ℕ) → ℂ} (hw : IsAddWeight w) : w 0 = 0 := by
  have h := hw 0 0
  rw [add_zero] at h
  linear_combination -h

theorem wderiv_one {w : (Fin n → ℕ) → ℂ} (hw : IsAddWeight w) :
    wderiv w (1 : FastSeries n) = 0 := by
  apply ser_ext
  intro μ
  rw [cf_wderiv, cf_one]
  by_cases h0 : μ = 0
  · subst h0
    simp [hw.zero, cf]
  · simp [h0, cf]

theorem cf_zero (μ : Fin n → ℕ) : cf (0 : FastSeries n) μ = 0 := by
  simp [cf]

/-- The restricted input unit along the restricted graph is the universal one in the
joint ring. -/
theorem inputGraph_trunc (S : MixedSpec) (h : S.damped = true) {N : ℕ}
    (x : MixedChartParameter S) {ν : MixedFastIndex S}
    (hν : ν ∈ leftSet S N ∩ rightSet S N) :
    mixedStateComposition S
        (fun κ v => mixedInputUnit (rightTruncState S N (fastInputLog S)) x v κ)
        (fun κ => leftTrunc S N (fastGraph S) κ x) ν = fastInputGraph S x ν := by
  unfold fastInputGraph
  refine mixedStateComposition_congr S (fun κ hκ j => ?_) (fun κ hκ => ?_)
  · congr 1
    funext v
    unfold mixedInputUnit
    refine mixedCoefficientAnalytic_congr _ (fun ν' hν' => ?_)
    have hB : mixedChartRightCharge S ν' < N :=
      lt_of_le_of_lt (mixedChartCharge_mono S h (le_trans hν' hκ)).2 hν.2
    rw [rightTruncState_of_lt hB]
  · rw [leftTrunc_of_lt (lt_of_le_of_lt (mixedChartCharge_mono S h hκ).1 hν.1)]

/-- The balanced normalization `Ψ(φ) t₁ = 1` in the joint ring.
Source: `08-mixed.tex:877–886`. -/
theorem fastLinear_normalization (S : MixedSpec) (h : S.damped = true) (R : FastChartRoom S)
    {N : ℕ} (μ : MixedFastIndex S) (x : MixedChartParameter S)
    (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius))
    (hA : mixedChartLeftCharge S μ < N) (hB : mixedChartRightCharge S μ < N) :
    mixedCoefficientProduct
      (fun ν => mixedStateComposition S
        (fun κ v => mixedInputUnit (rightTruncState S N (fastInputLog S)) x v κ)
        (fun κ => leftTrunc S N (fastGraph S) κ x) ν)
      (fun ν => leftTrunc S N (fastFiber S 1) ν x) μ = if μ = 0 then 1 else 0 := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  have hJ := hO.inter hI
  have hw : IsAddWeight (imbW S) := mixedChartImbalance_isAddWeight S
  set J := leftSet S N ∩ rightSet S N with hJdef
  set d := ser (fastLinearDefect S x) with hd
  have hc : MvPowerSeries.constantCoeff d = fastLinearDefect S x 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hd]
    simp [ser, MvPowerSeries.coeff_apply]
  set V := scomp (fun j => iteratedDeriv j (fun z : ℂ => z⁻¹) (MvPowerSeries.constantCoeff d) /
    (j.factorial : ℂ)) (d - MvPowerSeries.C (MvPowerSeries.constantCoeff d)) with hV
  have hdV : d * V = 1 :=
    mul_scomp_inv (by rw [hc, fastLinearDefect_zero]; exact one_ne_zero)
  -- the defect is balanced in the joint ring
  have hdbal : AgreeOn J (wderiv (imbW S) d) 0 :=
    ((linearDefect_agree S h R x hx).wderiv (imbW S)).trans (wderiv_linearDefect S h R x hx)
  -- hence so is its reciprocal
  have hzero : wderiv (imbW S) d * V + d * wderiv (imbW S) V = 0 := by
    rw [← wderiv_mul hw, hdV, wderiv_one hw]
  have e1 : d * wderiv (imbW S) V = 0 - wderiv (imbW S) d * V := by
    linear_combination hzero
  have a1 : AgreeOn J (d * wderiv (imbW S) V) 0 := by
    rw [e1]
    refine ((AgreeOn.refl J 0).sub (hdbal.mul hJ (AgreeOn.refl J V))).trans
      (AgreeOn.of_eq ?_)
    ring
  have hVbal : AgreeOn J (wderiv (imbW S) V) 0 := by
    have a2 := (AgreeOn.refl J V).mul hJ a1
    refine (AgreeOn.of_eq ?_).trans (a2.trans (AgreeOn.of_eq (mul_zero V)))
    rw [← mul_assoc, mul_comm V d, hdV, one_mul]
  -- the balanced reciprocal is the reciprocal in the joint ring
  have hρ : AgreeOn J (ser (fastBalancedReciprocal S x)) V := by
    intro ν hν
    rw [cf_ser]
    by_cases hb : mixedChartImbalance S ν = 0
    · rw [fastBalancedReciprocal, if_pos hb, mixedCoefficientAnalytic_eq_cf, hV, hc]
    · rw [fastBalancedReciprocal, if_neg hb]
      have := hVbal ν hν
      rw [cf_wderiv, cf_zero] at this
      have hb' : imbW S ν ≠ 0 := by simpa [imbW] using hb
      exact ((mul_eq_zero.mp this).resolve_left hb').symm
  -- assemble
  rw [mixedCoefficientProduct_eq_cf]
  have hΨ : AgreeOn J (ser fun ν => mixedStateComposition S
      (fun κ v => mixedInputUnit (rightTruncState S N (fastInputLog S)) x v κ)
      (fun κ => leftTrunc S N (fastGraph S) κ x) ν)
      (vcomp (inputUnitSer S x) (graphSer S x)) := by
    intro ν hν
    rw [cf_ser, inputGraph_trunc S h x hν, ← cf_ser (fastInputGraph S x) ν]
    exact inputGraph_agree S h R x hx ν hν
  have ht : AgreeOn J (ser fun ν => leftTrunc S N (fastFiber S 1) ν x)
      (ser (fastLinearSeed S x) * V) := by
    have e : AgreeOn J (ser fun ν => leftTrunc S N (fastFiber S 1) ν x)
        (ser fun ν => fastFiberOne S ν x) := by
      intro ν hν
      rw [cf_ser, cf_ser, leftTrunc_of_lt hν.1, fastFiber_one]
    rw [fastFiberOne_ser] at e
    exact e.trans ((AgreeOn.refl J _).mul hJ hρ)
  have hfin := (hΨ.mul hJ ht).trans (AgreeOn.of_eq (mul_assoc _ _ _).symm) |>.trans
    (((linearDefect_agree S h R x hx).symm.mul hJ (AgreeOn.refl J V)).trans
      (AgreeOn.of_eq hdV))
  rw [hfin μ ⟨hA, hB⟩, cf_one]

end Hilbert16.MixedLayers
