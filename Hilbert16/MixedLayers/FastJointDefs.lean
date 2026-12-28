import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastInputEquation
import Hilbert16.MixedLayers.FastJointRing
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastLinearNormalization
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.FastSubstitution
import Hilbert16.MixedLayers.Pending.AgreeStateProduct
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.CompositionSeries
import Hilbert16.MixedLayers.Pending.DiagonalKernel
import Hilbert16.MixedLayers.Pending.FastGraphFix
import Hilbert16.MixedLayers.Pending.FastGraphSeries
import Hilbert16.MixedLayers.Pending.FastInputCoeffEquation
import Hilbert16.MixedLayers.Pending.FastInputSeries
import Hilbert16.MixedLayers.Pending.FiberCompositionSeries
import Hilbert16.MixedLayers.Pending.FieldRowVanish
import Hilbert16.MixedLayers.Pending.OperationAnalytic
import Hilbert16.MixedLayers.Pending.PrimitiveTaylor
import Hilbert16.MixedLayers.Pending.VcompC
/-!
# Arrays of the joint inverse

The graph, the substituted fibers, the substituted input coordinate and the
composition `K(u) = Φ(T(u))` as joint series, with elementary facts about them.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable (S : MixedSpec)

/-- The output graph restricted to the output quotient. -/
def jointGraph (N : ℕ) (x : MixedChartParameter S) : MixedFastIndex S → ℂ :=
  fun ν => leftTrunc S N (fastGraph S) ν x

/-- The balanced detuning restricted to the output quotient. -/
def jointBeta (N : ℕ) (x : MixedChartParameter S) : MixedFastIndex S → ℂ :=
  fun ν => leftTrunc S N (fastBeta S) ν x

/-- The output fibers with the balanced detuning substituted for the scalar. -/
def jointFiber (N : ℕ) (x : MixedChartParameter S) (k : ℕ) : MixedFastIndex S → ℂ :=
  fun ν => mixedDetuningSubstitution S (leftTrunc S N (fastFiber S k))
    (leftTrunc S N (fastBeta S)) x ν

/-- The input coordinate with the balanced detuning substituted for the scalar. -/
def jointInput (N : ℕ) (x : MixedChartParameter S) : MixedFastIndex S → ℂ → ℂ :=
  fun ν v => mixedInputDetuningSubstitution S (rightTruncState S N (fastInputLog S))
    (rightTrunc S N (fastConstant S)) (leftTrunc S N (fastBeta S)) x v ν

/-- The output fiber change `T(u) = φ + Σ_{k ≥ 1} t_k u^k` as a joint series. -/
def jointT (N : ℕ) (x : MixedChartParameter S) :
    FastSeries (S.left.count + S.right.count + 1) :=
  fiberSer (jointGraph S N x) (jointFiber S N x)

/-- The input constant with the balanced detuning substituted for the scalar. -/
def constantSub (N : ℕ) (x : MixedChartParameter S) :
    FastSeries (S.left.count + S.right.count) :=
  vcomp (taylorSeries fun ν z => rightTrunc S N (fastConstant S) ν (x.1, z, x.2.2))
    (ser (jointBeta S N x))

/-- The state series of the substituted input coordinate `Φ = f + ∫₀^v Ψ`. -/
def inputCoordSer (N : ℕ) (x : MixedChartParameter S) :
    StateSeries (S.left.count + S.right.count) :=
  PowerSeries.mk fun j => if j = 0 then constantSub S N x
    else MvPowerSeries.C (1 / (j : ℂ)) * PowerSeries.coeff (j - 1) (inputUnitSer S x)

/-- The composition `K(u) = Φ(T(u))` as a joint series. -/
def jointK (N : ℕ) (x : MixedChartParameter S) :
    FastSeries (S.left.count + S.right.count + 1) :=
  vcomp (liftS (inputCoordSer S N x)) (jointT S N x)

variable {S}
theorem mixedChartCharge_nonneg (h : S.damped = true) (μ : MixedFastIndex S) :
    0 ≤ mixedChartLeftCharge S μ ∧ 0 ≤ mixedChartRightCharge S μ := by
  have h0 := mixedChartCharge_mono S h (ν := 0) (μ := μ) (fun i => Nat.zero_le _)
  have e1 : mixedChartLeftCharge S 0 = 0 := by
    simp [mixedChartLeftCharge, mixedLeftCost]
  have e2 : mixedChartRightCharge S 0 = 0 := by
    simp [mixedChartRightCharge, mixedRightCost]
  rw [e1, e2] at h0
  exact h0

/-- On the joint quotient the imbalance is smaller than the cutoff. -/
theorem norm_imbalance_lt (h : S.damped = true) {N : ℕ} {μ : MixedFastIndex S}
    (hμ : μ ∈ leftSet S N ∩ rightSet S N) : ‖(mixedChartImbalance S μ : ℂ)‖ < N := by
  have h0 := mixedChartCharge_nonneg h μ
  have hA : mixedChartLeftCharge S μ < N := hμ.1
  have hB : mixedChartRightCharge S μ < N := hμ.2
  rw [Complex.norm_ratCast]
  have : |mixedChartImbalance S μ| < N := by
    unfold mixedChartImbalance
    rw [abs_lt]
    constructor <;> linarith [h0.1, h0.2]
  exact_mod_cast this

theorem constantCoeff_jointT (x : MixedChartParameter S) (N : ℕ) :
    MvPowerSeries.constantCoeff (jointT S N x) = 0 :=
  constantCoeff_fiberSer (by simp [jointGraph, leftTrunc, fastGraph_zero]) _

theorem cf_mul_natCast {n : ℕ} (s : FastSeries n) (k : ℕ) (μ : Fin n → ℕ) :
    cf (s * (k : FastSeries n)) μ = cf s μ * k := by
  rw [← map_natCast (MvPowerSeries.C (σ := Fin n) (R := ℂ)), mul_comm, cf_C_mul, mul_comm]

theorem cf_mul_natCast_add_one {n : ℕ} (s : FastSeries n) (k : ℕ) (μ : Fin n → ℕ) :
    cf (s * ((k : FastSeries n) + 1)) μ = cf s μ * ((k : ℂ) + 1) := by
  rw [show ((k : FastSeries n) + 1) = ((k + 1 : ℕ) : FastSeries n) by push_cast; rfl,
    cf_mul_natCast]
  push_cast
  ring

theorem cf_C_add_C_mul {n : ℕ} (a b : ℂ) (s : FastSeries n) (μ : Fin n → ℕ) :
    cf ((MvPowerSeries.C a + MvPowerSeries.C b) * s) μ = (a + b) * cf s μ := by
  rw [← map_add, cf_C_mul]

theorem derivative_vwderiv {n : ℕ} (w : (Fin n → ℕ) → ℂ) (f : StateSeries n) :
    PowerSeries.derivative (vwderiv w f) = vwderiv w (PowerSeries.derivative f) := by
  ext j : 1
  apply ser_ext
  intro μ
  simp only [PowerSeries.coeff_derivative, vwderiv, PowerSeries.coeff_mk]
  have e : ((j : FastSeries n) + 1) = ((j + 1 : ℕ) : FastSeries n) := by push_cast; rfl
  rw [e, cf_mul_natCast, cf_wderiv, cf_wderiv, cf_mul_natCast]
  ring

theorem fastFiberOne_scalar (x : MixedChartParameter S) (z : ℂ) (ν : MixedFastIndex S) :
    fastFiberOne S ν (x.1, z, x.2.2) = fastFiberOne S ν x := rfl

theorem jointBeta_zero (N : ℕ) (x : MixedChartParameter S) : jointBeta S N x 0 = 0 := by
  simp [jointBeta, leftTrunc, fastBeta]

/-- The linear fiber does not depend on the scalar, so substitution leaves it unchanged. -/
theorem jointFiber_one (N : ℕ) (x : MixedChartParameter S) :
    jointFiber S N x 1 = fun ν => leftTrunc S N (fastFiber S 1) ν x := by
  funext ν
  rw [jointFiber, mixedDetuningSubstitution, mixedStateComposition_eq_cf S _
    (φ := fun ν => leftTrunc S N (fastBeta S) ν x) (jointBeta_zero N x)]
  have e : (fun ν z => leftTrunc S N (fastFiber S 1) ν (x.1, z, x.2.2)) =
      fun ν (_ : ℂ) => leftTrunc S N (fastFiber S 1) ν x := by
    funext ν z
    simp only [leftTrunc, fastFiber_one, fastFiberOne_scalar]
  rw [e, taylorSeries_const, vcomp_C, cf_ser]

theorem wderiv_jointBeta (N : ℕ) (x : MixedChartParameter S) :
    wderiv (imbW S) (ser (jointBeta S N x)) = 0 :=
  ser_ext fun ν => by
    rw [cf_wderiv, cf_ser, cf_zero, jointBeta, leftTrunc, fastBeta]
    by_cases hb : ν ≠ 0 ∧ mixedChartImbalance S ν = 0
    · simp [imbW, hb.2]
    · simp [hb]

theorem constantCoeff_jointBeta (N : ℕ) (x : MixedChartParameter S) :
    MvPowerSeries.constantCoeff (ser (jointBeta S N x)) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [ser, MvPowerSeries.coeff_apply, jointBeta, leftTrunc, fastBeta]

theorem jointBeta_agree (h : S.damped = true) (N : ℕ) (x : MixedChartParameter S) :
    AgreeOn (rightSet S N) (ser (jointBeta S N x)) (betaSer S x) := by
  intro ν hν
  rw [cf_ser, betaSer, cf_ser, jointBeta, leftTrunc]
  by_cases hA : mixedChartLeftCharge S ν < N
  · rw [if_pos hA]
  · rw [if_neg hA, fastBeta, if_neg]
    rintro ⟨-, hbal⟩
    apply hA
    have : mixedChartRightCharge S ν = mixedChartLeftCharge S ν := by
      unfold mixedChartImbalance at hbal
      linarith
    rw [← this]
    exact hν

theorem fieldSer_coeff_zero (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) :
    PowerSeries.coeff 0 (fieldSer S η) = ser fun ν => mixedChartField S η ν 0 :=
  ser_ext fun κ => by
    rw [fieldSer, cf_coeff_taylorSeries, cf_ser, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, fastField]
    by_cases hκ : κ = 0
    · subst hκ
      rw [if_pos rfl]
      have := mixedChartField_zero_row S h hη 0
      rw [iteratedDeriv_zero] at this
      exact this.symm
    · rw [if_neg hκ]

/-- The input constant is analytic in the external scalar at zero. -/
theorem constant_scalar_analytic {N M : ℕ} (hM : 1 ≤ M) {ρ : ℝ} {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M ρ) (ν : MixedFastIndex S) :
    AnalyticAt ℂ (fun z => rightTrunc S N (fastConstant S) ν (x.1, z, x.2.2)) 0 := by
  have hpole : (mixedChartImbalance S ν : ℂ) + x.1 ≠ 0 := by
    have := hx.2.2.2.2.2 ν 1 one_ne_zero (by simpa using hM)
    simpa using this
  rw [show (fun z => rightTrunc S N (fastConstant S) ν (x.1, z, x.2.2)) = fun z =>
      if mixedChartRightCharge S ν < N then
        (-mixedCoefficientProduct (fun ν' => mixedChartField S x.2.2 ν' 0)
          (mixedInputUnit (fastInputLog S) x 0) ν) / ((mixedChartImbalance S ν : ℂ) + x.1 - z)
      else 0 from by funext z; simp only [rightTrunc, fastConstant]; rfl]
  by_cases hB : mixedChartRightCharge S ν < N
  · simp only [hB, if_true]
    exact analyticAt_const.div (analyticAt_const.sub analyticAt_id) (by simpa using hpole)
  · simp only [hB, if_false]
    exact analyticAt_const

/-- The derivative of the substituted input coordinate is the input unit. -/
theorem derivative_inputCoordSer (N : ℕ) (x : MixedChartParameter S) :
    PowerSeries.derivative (inputCoordSer S N x) = inputUnitSer S x := by
  ext j : 1
  rw [PowerSeries.coeff_derivative, inputCoordSer, PowerSeries.coeff_mk,
    if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
  have e : ((j : FastSeries (S.left.count + S.right.count)) + 1) =
      MvPowerSeries.C ((j : ℂ) + 1) := by simp
  rw [e, mul_comm, ← mul_assoc, ← map_mul]
  have : ((j : ℂ) + 1) * (1 / ((j + 1 : ℕ) : ℂ)) = 1 := by
    push_cast
    field_simp
  rw [this, map_one, one_mul]

end Hilbert16.MixedLayers
