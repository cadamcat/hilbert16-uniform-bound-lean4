import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputCoordinate
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastBetaOutput
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastInputEquation
import Hilbert16.MixedLayers.FastJointDefs
import Hilbert16.MixedLayers.FastJointOutput
import Hilbert16.MixedLayers.FastJointRing
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastLinearNormalization
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.FastSubstitution
import Hilbert16.MixedLayers.Pending.AgreeMul
import Hilbert16.MixedLayers.Pending.AgreeStateProduct
import Hilbert16.MixedLayers.Pending.AnalyticCongr
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.ChargeSetsLower
import Hilbert16.MixedLayers.Pending.CompositionSeries
import Hilbert16.MixedLayers.Pending.DiagonalKernel
import Hilbert16.MixedLayers.Pending.FastInputSeries
import Hilbert16.MixedLayers.Pending.FiberCompositionSeries
import Hilbert16.MixedLayers.Pending.ImbalanceAdditive
import Hilbert16.MixedLayers.Pending.InputUnitTaylor
import Hilbert16.MixedLayers.Pending.OperationAnalytic
import Hilbert16.MixedLayers.Pending.PrimitiveTaylor
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Pending.SliceLiftMul
import Hilbert16.MixedLayers.Pending.VcompAdd
import Hilbert16.MixedLayers.Pending.VcompC
import Hilbert16.MixedLayers.Pending.VcompChain
import Hilbert16.MixedLayers.Pending.VcompCongr
import Hilbert16.MixedLayers.Pending.VcompMul
import Hilbert16.MixedLayers.Pending.VcompX
/-!
# The joint inverse of the input and output coordinates

After the balanced detuning `β` is substituted for the external scalar, the
input coordinate `Φ` and the output fiber change `T(u) = φ + Σ t_m u^m` satisfy
the two conjugacy equations in the joint ring:
`ΔΦ + (-c v + g) Φ_v = (β - c) Φ` and `ΔT + (β - c) u T_u = -c T + g(T)` through
fiber order `M`. Hence `K(u) = Φ(T(u))` satisfies `ΔK + (β - c)(u ∂_u - 1) K = 0`;
its coefficients of fiber degree `m ≠ 1` lie in the kernel of the invertible
operator `Δ - (m - 1)(c - β)` and vanish, and the linear coefficient is
`Ψ(φ) t₁ = 1`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : MixedSpec}

/-- The substituted input constant solves `(Δ + c - β) f = -g(0) Ψ(0)` in the input ring.
Source: `08-mixed.tex:857–864,903–905`. -/
theorem constantSub_equation (h : S.damped = true) (R : FastChartRoom S) {N M : ℕ} (hM : 1 ≤ M)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius)) :
    AgreeOn (rightSet S N)
      (wderiv (imbW S) (constantSub S N x) + MvPowerSeries.C x.1 * constantSub S N x -
        ser (jointBeta S N x) * constantSub S N x)
      (-(PowerSeries.coeff 0 (fieldSer S x.2.2) * PowerSeries.coeff 0 (inputUnitSer S x))) := by
  obtain ⟨-, hI⟩ := chargeSets_isLowerSet S h N
  have hxb : x ∈ fastBaseDomain S N (4 * R.parameterRadius) :=
    mixedFastChartDomain_subset_base S N M _ hx
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hxb.2.2.2 R.four_parameter_le
  set A : MixedFastIndex S → ℂ → ℂ := fun ν z => rightTrunc S N (fastConstant S) ν (x.1, z, x.2.2)
    with hAdef
  set r : MixedFastIndex S → ℂ := fun ν =>
    -mixedCoefficientProduct (fun ν' => mixedChartField S x.2.2 ν' 0)
      (mixedInputUnit (fastInputLog S) x 0) ν with hr
  have hpole : ∀ ν, (mixedChartImbalance S ν : ℂ) + x.1 ≠ 0 := by
    intro ν
    have := hx.2.2.2.2.2 ν 1 one_ne_zero (by simpa using hM)
    simpa using this
  have hA_eq : ∀ ν, A ν = fun z => if mixedChartRightCharge S ν < N then
      r ν / ((mixedChartImbalance S ν : ℂ) + x.1 - z) else 0 := by
    intro ν
    funext z
    simp only [hAdef, rightTrunc, fastConstant, hr]
    rfl
  have hAan : ∀ ν, AnalyticAt ℂ (A ν) 0 := by
    intro ν
    rw [hA_eq ν]
    by_cases hB : mixedChartRightCharge S ν < N
    · simp only [hB, if_true]
      exact analyticAt_const.div (analyticAt_const.sub analyticAt_id) (by simpa using hpole ν)
    · simp only [hB, if_false]
      exact analyticAt_const
  have key := taylorSeries_affine_mul hAan (imbW S) x.1 (-1)
  have hloc : ∀ j, AgreeOn (rightSet S N)
      (PowerSeries.coeff j (vwderiv (imbW S) (taylorSeries A) +
        PowerSeries.C (MvPowerSeries.C x.1) * taylorSeries A +
        PowerSeries.C (MvPowerSeries.C (-1)) * PowerSeries.X * taylorSeries A))
      (PowerSeries.coeff j (PowerSeries.C (ser r))) := by
    intro j κ hκ
    rw [← key, ← taylorSeries_const, cf_coeff_taylorSeries, cf_coeff_taylorSeries]
    congr 1
    apply Filter.EventuallyEq.iteratedDeriv_eq
    have hne : ∀ᶠ z in nhds (0 : ℂ), (mixedChartImbalance S κ : ℂ) + x.1 - z ≠ 0 :=
      ((continuous_const.sub continuous_id).continuousAt (x := (0 : ℂ))).eventually_ne
        (by simpa using hpole κ)
    filter_upwards [hne] with z hz
    rw [hA_eq κ]
    simp only [imbW]
    rw [if_pos (show mixedChartRightCharge S κ < N from hκ)]
    field_simp
    ring
  have hsub := AgreeOn.vcomp hI hloc (AgreeOn.refl _ (ser (jointBeta S N x)))
  have hβ0 := constantCoeff_jointBeta (S := S) N x
  rw [vcomp_C, vcomp_add, vcomp_add, vcomp_mul hβ0, vcomp_mul hβ0, vcomp_mul hβ0, vcomp_C,
    vcomp_C, vcomp_X hβ0, ← wderiv_vcomp_balanced (w := imbW S) (mixedChartImbalance_isAddWeight S) hβ0
    (wderiv_jointBeta N x)] at hsub
  refine (AgreeOn.of_eq ?_).trans (hsub.trans ?_)
  · rw [constantSub]
    simp only [map_neg, map_one]
    ring
  · intro ν hν
    rw [cf_ser, hr]
    dsimp only
    rw [mixedCoefficientProduct_eq_cf, fieldSer_coeff_zero h hη]
    simp only [cf, map_neg]
    congr 1
    refine (AgreeOn.mul hI (AgreeOn.refl _ _) (fun κ hκ => ?_)) ν hν
    rw [cf_ser, ← inputUnit_taylor S h R x hxb κ hκ 0, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]

/-- Input conjugacy `ΔΦ + (-c v + g) Φ_v - (β - c) Φ = 0` in the joint ring.
Source: `08-mixed.tex:899–906`. -/
theorem inputCoord_conjugacy (h : S.damped = true) (R : FastChartRoom S) {N M : ℕ} (hM : 1 ≤ M)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius))
    (j : ℕ) :
    AgreeOn (leftSet S N ∩ rightSet S N)
      (PowerSeries.coeff j
        (vwderiv (imbW S) (inputCoordSer S N x) -
          PowerSeries.C (MvPowerSeries.C x.1) * PowerSeries.X * inputUnitSer S x +
          fieldSer S x.2.2 * inputUnitSer S x +
          PowerSeries.C (MvPowerSeries.C x.1 - ser (jointBeta S N x)) * inputCoordSer S N x)) 0 := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  have hJ := hO.inter hI
  have hxb : x ∈ fastBaseDomain S N (4 * R.parameterRadius) :=
    mixedFastChartDomain_subset_base S N M _ hx
  -- the input equation in state-series form
  have hEc : ∀ m, AgreeOn (leftSet S N ∩ rightSet S N) (PowerSeries.coeff m
      (vwderiv (imbW S) (inputSer S x) -
        PowerSeries.C (MvPowerSeries.C x.1) * PowerSeries.X * PowerSeries.derivative (inputSer S x) +
        PowerSeries.derivative (fieldSer S x.2.2) +
        fieldSer S x.2.2 * PowerSeries.derivative (inputSer S x) -
        PowerSeries.C (ser (jointBeta S N x)))) 0 := by
    intro m μ hμ
    have hs := fastInput_series S h x hxb m μ hμ.2
    have hβ := jointBeta_agree h N x μ hμ.2
    rw [cf_zero]
    simp only [map_sub, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_C, vwderiv, PowerSeries.coeff_mk, cf_sub', cf_add', cf_C_add_C_mul,
      cf_C_mul, cf_mul_natCast_add_one] at hs ⊢
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [PowerSeries.coeff_zero_X_mul, if_true, cf_zero, CharP.cast_eq_zero, zero_mul,
        mul_zero, sub_zero, zero_add] at hs ⊢
      linear_combination hs - hβ
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, cf_mul_natCast_add_one,
        Nat.succ_ne_zero, if_false, cf_zero] at hs ⊢
      push_cast at hs ⊢
      linear_combination hs
  -- the derivative of the defect is `Ψ E`
  have hdF : PowerSeries.derivative
      (vwderiv (imbW S) (inputCoordSer S N x) -
        PowerSeries.C (MvPowerSeries.C x.1) * PowerSeries.X * inputUnitSer S x +
        fieldSer S x.2.2 * inputUnitSer S x +
        PowerSeries.C (MvPowerSeries.C x.1 - ser (jointBeta S N x)) * inputCoordSer S N x) =
      inputUnitSer S x *
        (vwderiv (imbW S) (inputSer S x) -
          PowerSeries.C (MvPowerSeries.C x.1) * PowerSeries.X * PowerSeries.derivative (inputSer S x) +
          PowerSeries.derivative (fieldSer S x.2.2) +
          fieldSer S x.2.2 * PowerSeries.derivative (inputSer S x) -
          PowerSeries.C (ser (jointBeta S N x))) := by
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_C,
      PowerSeries.derivative_X, mul_zero, add_zero, zero_add, mul_one, derivative_vwderiv,
      derivative_inputCoordSer, vwderiv_inputUnitSer, derivative_inputUnitSer]
    ring
  have hdFc : ∀ m, AgreeOn (leftSet S N ∩ rightSet S N) (PowerSeries.coeff m (PowerSeries.derivative
      (vwderiv (imbW S) (inputCoordSer S N x) -
        PowerSeries.C (MvPowerSeries.C x.1) * PowerSeries.X * inputUnitSer S x +
        fieldSer S x.2.2 * inputUnitSer S x +
        PowerSeries.C (MvPowerSeries.C x.1 - ser (jointBeta S N x)) * inputCoordSer S N x))) 0 := by
    intro m
    rw [hdF]
    refine (AgreeOn.coeff_mul_state hJ (fun k => AgreeOn.refl _ _)
      (fun k => (hEc k).trans (AgreeOn.of_eq (map_zero _).symm)) m).trans (AgreeOn.of_eq ?_)
    rw [mul_zero, map_zero]
  -- the constant term
  have hF0 : AgreeOn (leftSet S N ∩ rightSet S N) (PowerSeries.coeff 0
      (vwderiv (imbW S) (inputCoordSer S N x) -
        PowerSeries.C (MvPowerSeries.C x.1) * PowerSeries.X * inputUnitSer S x +
        fieldSer S x.2.2 * inputUnitSer S x +
        PowerSeries.C (MvPowerSeries.C x.1 - ser (jointBeta S N x)) * inputCoordSer S N x)) 0 := by
    have hc := (constantSub_equation h R hM hx).mono
      (Set.inter_subset_right (s := leftSet S N) (t := rightSet S N))
    have e : PowerSeries.coeff 0
        (vwderiv (imbW S) (inputCoordSer S N x) -
          PowerSeries.C (MvPowerSeries.C x.1) * PowerSeries.X * inputUnitSer S x +
          fieldSer S x.2.2 * inputUnitSer S x +
          PowerSeries.C (MvPowerSeries.C x.1 - ser (jointBeta S N x)) * inputCoordSer S N x) =
        (wderiv (imbW S) (constantSub S N x) + MvPowerSeries.C x.1 * constantSub S N x -
          ser (jointBeta S N x) * constantSub S N x) +
        PowerSeries.coeff 0 (fieldSer S x.2.2) * PowerSeries.coeff 0 (inputUnitSer S x) := by
      simp only [map_add, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
        vwderiv, PowerSeries.coeff_mk, inputCoordSer, if_true, PowerSeries.coeff_mul,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_zero_C,
        PowerSeries.coeff_zero_X, mul_zero, zero_mul, sub_zero]
      ring
    rw [e]
    refine (hc.add (AgreeOn.refl _ _)).trans (AgreeOn.of_eq ?_)
    ring
  intro μ hμ
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    exact hF0 μ hμ
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have := hdFc k μ hμ
    rw [PowerSeries.coeff_derivative, cf_mul_natCast_add_one, cf_zero] at this
    rw [cf_zero]
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact (mul_eq_zero.mp this).resolve_right hk

/-- `ΔK + (β - c)(u ∂_u - 1) K = 0` through fiber order `M` in the joint ring.
Source: `08-mixed.tex:908–913`. -/
theorem jointK_conjugacy (h : S.damped = true) (R : FastChartRoom S) {N M : ℕ} (hM : 1 ≤ M)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius)) :
    AgreeOn (fiberSet (leftSet S N ∩ rightSet S N) M)
      (wderiv (frontWeight (imbW S)) (jointK S N x) +
        liftF (ser (jointBeta S N x) - MvPowerSeries.C x.1) *
          (wderiv lastW (jointK S N x) - jointK S N x)) 0 := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  have hJ' := fiberSet_isLowerSet (hO.inter hI) M
  set J' := fiberSet (leftSet S N ∩ rightSet S N) M
  set T := jointT S N x
  set Φ := inputCoordSer S N x
  set Ψ := inputUnitSer S x
  set g := fieldSer S x.2.2
  set b := ser (jointBeta S N x) - MvPowerSeries.C x.1 with hb
  have hT0 : MvPowerSeries.constantCoeff T = 0 := constantCoeff_jointT x N
  have hwF : IsAddWeight (frontWeight (imbW S)) :=
    frontWeight_isAddWeight (mixedChartImbalance_isAddWeight S)
  have hwL : IsAddWeight (lastW : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℂ) := by
    intro μ ν
    simp [lastW]
  -- chain rules
  have hF : wderiv (frontWeight (imbW S)) (jointK S N x) =
      vcomp (liftS (vwderiv (imbW S) Φ)) T + vcomp (liftS Ψ) T * wderiv (frontWeight (imbW S)) T := by
    rw [jointK, wderiv_vcomp hwF hT0, vwderiv_front_liftS, derivative_liftS,
      derivative_inputCoordSer]
  have hL : wderiv lastW (jointK S N x) = vcomp (liftS Ψ) T * wderiv lastW T := by
    rw [jointK, wderiv_vcomp hwL hT0, vwderiv_last_liftS, vcomp_zero, zero_add, derivative_liftS,
      derivative_inputCoordSer]
  -- the input conjugacy, lifted and composed
  set I := vwderiv (imbW S) Φ - PowerSeries.C (MvPowerSeries.C x.1) * PowerSeries.X * Ψ +
    g * Ψ + PowerSeries.C (MvPowerSeries.C x.1 - ser (jointBeta S N x)) * Φ with hI_def
  have hl0 : liftS (0 : StateSeries (S.left.count + S.right.count)) = 0 := by
    simp [liftS_eq_map]
  have hIa : AgreeOn J' (vcomp (liftS I) T) 0 := by
    have := AgreeOn.vcomp hJ' (φ := T) (φ' := T) (f := liftS I) (f' := liftS 0)
      (fun j => AgreeOn.liftS_coeff (fun j' => (inputCoord_conjugacy h R hM hx j').trans
        (AgreeOn.of_eq (by rw [map_zero]))) M j) (AgreeOn.refl _ _)
    refine this.trans (AgreeOn.of_eq ?_)
    rw [hl0, vcomp_zero]
  have hIe : vcomp (liftS I) T =
      vcomp (liftS (vwderiv (imbW S) Φ)) T - liftF (MvPowerSeries.C x.1) * T * vcomp (liftS Ψ) T +
        vcomp (liftS g) T * vcomp (liftS Ψ) T - liftF b * jointK S N x := by
    rw [hI_def, liftS_add, liftS_add, liftS_sub, liftS_mul, liftS_mul, liftS_mul, liftS_mul,
      liftS_C, liftS_C, liftS_X, vcomp_add, vcomp_add, vcomp_sub, vcomp_mul hT0, vcomp_mul hT0,
      vcomp_mul hT0, vcomp_mul hT0, vcomp_C, vcomp_C, vcomp_X hT0, hb]
    change _ = _ - liftF (ser (jointBeta S N x) - MvPowerSeries.C x.1) * vcomp (liftS Φ) T
    rw [liftF_sub, liftF_sub]
    ring
  have hO' := jointT_conjugacy h R hM hx
  rw [hF, hL]
  have e : vcomp (liftS (vwderiv (imbW S) Φ)) T + vcomp (liftS Ψ) T * wderiv (frontWeight (imbW S)) T +
      liftF b * (vcomp (liftS Ψ) T * wderiv lastW T - jointK S N x) =
      vcomp (liftS I) T + vcomp (liftS Ψ) T *
        (wderiv (frontWeight (imbW S)) T + liftF b * wderiv lastW T +
          liftF (MvPowerSeries.C x.1) * T - vcomp (liftS g) T) := by
    rw [hIe]
    ring
  rw [e]
  refine (hIa.add ((AgreeOn.refl J' (vcomp (liftS Ψ) T)).mul hJ' hO')).trans
    (AgreeOn.of_eq (by ring))

theorem inputUnit_state_analytic (h : S.damped = true) (R : FastChartRoom S) {N : ℕ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius))
    (κ : MixedFastIndex S) :
    AnalyticAt ℂ (fun w => mixedInputUnit (rightTruncState S N (fastInputLog S)) x w κ) 0 := by
  have hr := R.state_positive
  have hU := rightTruncState_inputLog_analytic S h R x hx
  have := analyticOnNhd_mixedCoefficientAnalytic (U := Metric.ball (0 : ℂ) (8 * R.stateRadius))
    (μ := κ) Complex.exp
    (a := fun ν w => rightTruncState S N (fastInputLog S) ν (x, w)) (fun ν _ => hU ν)
    (fun j => by
      rw [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
      exact fun w hw => (hU 0 w hw).cexp)
  exact this 0 (Metric.mem_ball_self (by linarith))

/-- The state Taylor coefficients of the substituted input coordinate.
Source: `08-mixed.tex:857–864`. -/
theorem jointInput_taylor (h : S.damped = true) (R : FastChartRoom S) {N M : ℕ} (hM : 1 ≤ M)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius))
    (j : ℕ) :
    AgreeOn (leftSet S N ∩ rightSet S N) (PowerSeries.coeff j (taylorSeries (jointInput S N x)))
      (PowerSeries.coeff j (inputCoordSer S N x)) := by
  have hxb : x ∈ fastBaseDomain S N (4 * R.parameterRadius) :=
    mixedFastChartDomain_subset_base S N M _ hx
  set A : MixedFastIndex S → ℂ → ℂ := fun ν z => rightTrunc S N (fastConstant S) ν (x.1, z, x.2.2)
    with hAdef
  have hAan : ∀ ν, AnalyticAt ℂ (A ν) 0 := constant_scalar_analytic hM hx
  set I : MixedFastIndex S → ℂ → ℂ := fun ν v =>
    v * ∫ s in (0 : ℝ)..1, mixedInputUnit (rightTruncState S N (fastInputLog S)) x (v * (s : ℂ)) ν
    with hIdef
  have hform : ∀ κ, jointInput S N x κ = fun v => cf (constantSub S N x) κ + I κ v := by
    intro κ
    funext v
    rw [jointInput, mixedInputDetuningSubstitution, mixedStateComposition_eq_cf S _
      (φ := fun ν => leftTrunc S N (fastBeta S) ν x) (jointBeta_zero N x)]
    have e : (fun ν z => mixedInputCoordinate (rightTruncState S N (fastInputLog S))
        (rightTrunc S N (fastConstant S)) (x.1, z, x.2.2) v ν) = fun ν z => A ν z + I ν v := by
      funext ν z
      rfl
    rw [e, taylorSeries_add hAan (fun ν => analyticAt_const), taylorSeries_const, vcomp_add,
      vcomp_C, cf_add', cf_ser]
    rfl
  intro κ hκ
  rw [cf_coeff_taylorSeries, hform κ]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simp [hIdef, inputCoordSer]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [iteratedDeriv_const_add (Nat.succ_pos k), iteratedDeriv_succ_primitive
      (inputUnit_state_analytic h R hxb κ)]
    rw [inputCoordSer, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel,
      cf_C_mul, ← inputUnit_taylor S h R x hxb κ hκ.2 k]
    have e : (fun w => mixedInputUnit (rightTruncState S N (fastInputLog S)) x w κ) =
        fun w => mixedInputUnit (fastInputLog S) x w κ := by
      funext w
      unfold mixedInputUnit
      refine mixedCoefficientAnalytic_congr _ (fun ν' hν' => ?_)
      have hB : mixedChartRightCharge S ν' < N :=
        lt_of_le_of_lt (mixedChartCharge_mono S h hν').2 hκ.2
      rw [rightTruncState_of_lt hB]
    rw [e, Nat.factorial_succ]
    have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    push_cast
    field_simp

/-- The substituted input coordinate is the coefficient array of `Φ` in the joint ring.
Source: `08-mixed.tex:857–864`. -/
theorem jointK_eq (h : S.damped = true) (R : FastChartRoom S) {N M : ℕ} (hM : 1 ≤ M)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius))
    {μ : MixedFastIndex S} (hμ : μ ∈ leftSet S N ∩ rightSet S N) (m : ℕ) :
    mixedFiberComposition S (jointInput S N x) (jointGraph S N x) (jointFiber S N x) m μ =
      cf (jointK S N x) (Fin.append μ (fun _ : Fin 1 => m)) := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  have hJ := hO.inter hI
  have hxb : x ∈ fastBaseDomain S N (4 * R.parameterRadius) :=
    mixedFastChartDomain_subset_base S N M _ hx
  have hr := R.state_positive
  rw [mixedFiberComposition_eq_cf S _ (by simp [jointGraph, leftTrunc, fastGraph_zero])]
  refine AgreeOn.vcomp (fiberSet_isLowerSet hJ m)
    (fun j => AgreeOn.liftS_coeff (fun j' => jointInput_taylor h R hM hx j') m j)
    (AgreeOn.refl _ _) _ (append_mem_fiberSet hμ le_rfl)

/-- Fiber-degree coefficients `m ≠ 1` of `K` vanish in the joint ring.
Source: `08-mixed.tex:910–915`. -/
theorem jointK_eq_zero (h : S.damped = true) (R : FastChartRoom S) {N M m : ℕ} (hM : 1 ≤ M)
    (hmM : m ≤ M) (hm : m ≠ 1)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius))
    {μ : MixedFastIndex S} (hμ : μ ∈ leftSet S N ∩ rightSet S N) :
    cf (jointK S N x) (Fin.append μ (fun _ : Fin 1 => m)) = 0 := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  have hJ := hO.inter hI
  set X := slice m (jointK S N x)
  have hs := (jointK_conjugacy h R hM hx).slice hmM
  rw [slice_add, slice_wderiv_front, slice_liftF_mul, slice_sub, slice_wderiv_last] at hs
  have e : slice m (0 : FastSeries (S.left.count + S.right.count + 1)) = 0 :=
    ser_ext fun κ => by rw [cf_slice]; simp [cf]
  rw [e] at hs
  set k : ℂ := (m : ℂ) - 1 with hk
  have hk0 : k ≠ 0 := by
    rw [hk, sub_ne_zero]
    exact_mod_cast hm
  have hk1 : 1 ≤ ‖k‖ := by
    rcases Nat.lt_or_gt_of_ne hm with h1 | h1
    · have : m = 0 := by omega
      simp [hk, this]
    · have : (1 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast h1
        linarith
      rw [hk, show ((m : ℂ) - 1) = (((m : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact this
  have hX : AgreeOn (leftSet S N ∩ rightSet S N) X 0 := by
    refine agreeOn_zero_of_diagonal hJ (w := imbW S) (a := -(k * x.1))
      (b := MvPowerSeries.C k * ser (jointBeta S N x)) ?_ ?_ ?_
    · rw [map_mul, MvPowerSeries.constantCoeff_C]
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [ser, MvPowerSeries.coeff_apply, jointBeta, leftTrunc, fastBeta]
    · intro ν hν hzero
      have h1 := norm_imbalance_lt h hν
      have h2 : ‖k * x.1‖ ≤ ‖(mixedChartImbalance S ν : ℂ)‖ := by
        have : (mixedChartImbalance S ν : ℂ) = k * x.1 := by
          simp only [imbW] at hzero
          linear_combination hzero
        rw [this]
      have h3 : ‖x.1‖ ≤ ‖k * x.1‖ := by
        rw [norm_mul]
        nlinarith [norm_nonneg x.1]
      have h4 := hx.1
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    · refine (AgreeOn.of_eq ?_).trans hs
      simp only [hk, map_sub, map_mul, map_natCast, map_one, map_neg]
      ring
  have := hX μ hμ
  rwa [cf_slice, cf_zero] at this

/-- The linear fiber coefficient of `K` is `Ψ(φ) t₁ = 1` in the joint ring.
Source: `08-mixed.tex:913–915`. -/
theorem jointK_one (h : S.damped = true) (R : FastChartRoom S) {N M : ℕ} (hM : 1 ≤ M)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius))
    {μ : MixedFastIndex S} (hμ : μ ∈ leftSet S N ∩ rightSet S N) :
    cf (jointK S N x) (Fin.append μ (fun _ : Fin 1 => 1)) = if μ = 0 then 1 else 0 := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  have hJ := hO.inter hI
  have hxb : x ∈ fastBaseDomain S N (4 * R.parameterRadius) :=
    mixedFastChartDomain_subset_base S N M _ hx
  rw [← cf_slice, jointK, slice_one_vcomp_liftS (constantCoeff_jointT x N),
    derivative_inputCoordSer, jointT, slice_fiberSer, slice_fiberSer, if_pos rfl,
    if_neg one_ne_zero, jointFiber_one]
  rw [← fastLinear_normalization S h R μ x hxb hμ.1 hμ.2, mixedCoefficientProduct_eq_cf]
  refine (AgreeOn.mul hJ ?_ (AgreeOn.refl _ _)) μ hμ
  intro ν hν
  rw [cf_ser, mixedStateComposition_eq_cf S _ (φ := fun κ => leftTrunc S N (fastGraph S) κ x)
    (by simp [leftTrunc, fastGraph_zero])]
  refine AgreeOn.vcomp hJ (fun j => ?_) (AgreeOn.refl _ _) ν hν
  intro κ hκ
  rw [cf_coeff_taylorSeries, ← inputUnit_taylor S h R x hxb κ hκ.2 j]
  congr 2
  funext v
  unfold mixedInputUnit
  refine mixedCoefficientAnalytic_congr _ (fun ν' hν' => ?_)
  have hB : mixedChartRightCharge S ν' < N :=
    lt_of_le_of_lt (mixedChartCharge_mono S h hν').2 hκ.2
  rw [rightTruncState_of_lt hB]

/-- After substituting the balanced detuning for the external scalar, the input
coordinate inverts the output coordinate through fiber order `M` in the joint ring.
Source: `08-mixed.tex:899–917`. -/
theorem fastJoint_inverse (S : MixedSpec) (h : S.damped = true) (R : FastChartRoom S)
    {N M m : ℕ} (hM : 1 ≤ M) (hmM : m ≤ M) (μ : MixedFastIndex S) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius))
    (hA : mixedChartLeftCharge S μ < N) (hB : mixedChartRightCharge S μ < N) :
    mixedFiberComposition S
      (fun ν v => mixedInputDetuningSubstitution S (rightTruncState S N (fastInputLog S))
        (rightTrunc S N (fastConstant S)) (leftTrunc S N (fastBeta S)) x v ν)
      (fun ν => leftTrunc S N (fastGraph S) ν x)
      (fun k ν => mixedDetuningSubstitution S (leftTrunc S N (fastFiber S k))
        (leftTrunc S N (fastBeta S)) x ν) m μ =
      if μ = 0 ∧ m = 1 then 1 else 0 := by
  have hμ : μ ∈ leftSet S N ∩ rightSet S N := ⟨hA, hB⟩
  refine (jointK_eq h R hM hx hμ m).trans ?_
  by_cases hm : m = 1
  · subst hm
    rw [jointK_one h R hM hx hμ]
    simp
  · rw [jointK_eq_zero h R hM hmM hm hx hμ]
    simp [hm]

end Hilbert16.MixedLayers
