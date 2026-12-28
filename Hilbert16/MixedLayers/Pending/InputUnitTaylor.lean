import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.FastInputLogAnalytic
import Hilbert16.MixedLayers.Pending.OperationSeries
import Hilbert16.MixedLayers.Pending.ProductAnalytic
import Hilbert16.MixedLayers.Pending.ProductCongr
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Pending.TaylorProduct
import Hilbert16.MixedLayers.Pending.ToStateMul
import Hilbert16.MixedLayers.Pending.VcompTrunc
/-!
# State Taylor coefficients of the input unit
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem fastInputLog_taylorData (S : MixedSpec) (R : FastChartRoom S) {N : ℕ}
    (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius))
    (μ : MixedFastIndex S) (hB : mixedChartRightCharge S μ < N) :
    AnalyticAt ℂ (fun v => fastInputLog S μ (x, v)) 0 ∧
      ∀ j, iteratedDeriv j (fun v => fastInputLog S μ (x, v)) 0 /
          (j.factorial : ℂ) = fastInputCoeff S x.1 x.2.2 μ j := by
  let c : ℕ → ℂ := fun m => fastInputCoeff S x.1 x.2.2 μ m
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let ρ : NNReal := ⟨8 * R.stateRadius,
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) R.state_positive.le⟩
  have hpRadius : (ρ : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_eventually_le (R.inputMajorant μ)
    filter_upwards [] with m
    simp only [p, FormalMultilinearSeries.ofScalars_norm]
    rw [show (ρ : ℝ) = 8 * R.stateRadius by rfl]
    simpa [c] using R.input_coeff_bound N μ x m hx hB
  have hρ : (0 : NNReal) < ρ := by
    change (0 : ℝ) < 8 * R.stateRadius
    exact mul_pos (by norm_num : (0 : ℝ) < 8) R.state_positive
  have hpRadiusPos : 0 < p.radius := by
    exact lt_of_lt_of_le (by exact_mod_cast hρ) hpRadius
  have hsum : p.sum = fun v => fastInputLog S μ (x, v) := by
    funext v
    change FormalMultilinearSeries.ofScalarsSum c v = fastInputLog S μ (x, v)
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp [fastInputLog, c]
  have hp : HasFPowerSeriesAt (fun v => fastInputLog S μ (x, v)) p 0 := by
    exact (p.hasFPowerSeriesOnBall hpRadiusPos).hasFPowerSeriesAt.congr
      (Filter.Eventually.of_forall fun v => congrFun hsum v)
  let t : ℕ → ℂ := fun j =>
    iteratedDeriv j (fun v => fastInputLog S μ (x, v)) 0 / (j.factorial : ℂ)
  have ht : HasFPowerSeriesAt (fun v => fastInputLog S μ (x, v))
      (FormalMultilinearSeries.ofScalars ℂ t) 0 := hp.analyticAt.hasFPowerSeriesAt
  have hseries : FormalMultilinearSeries.ofScalars ℂ t =
      FormalMultilinearSeries.ofScalars ℂ c := by
    simpa [p] using ht.eq_formalMultilinearSeries hp
  have hcoeff : t = c :=
    FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hseries
  refine ⟨hp.analyticAt, fun j => ?_⟩
  have hj := congrFun hcoeff j
  dsimp [t, c] at hj
  exact hj

private theorem fastInputCoeff_zero_local (S : MixedSpec) (c : ℂ)
    (η : ComplexSpace S.ordinaryDimension) (m : ℕ) :
    fastInputCoeff S c η 0 m = 0 := by
  simp [fastInputCoeff, triangularFix, Function.iterate_succ_apply', fastInputStep]

private theorem jointFront_append_local (S : MixedSpec) (μ : MixedFastIndex S) (m : ℕ) :
    jointFront S (Fin.append μ (fun _ : Fin 1 => m)) = μ := by
  funext i
  simp [jointFront, Fin.append_left]

private theorem jointFront_zero_local (S : MixedSpec) :
    jointFront S (0 : Fin (S.left.count + S.right.count + 1) → ℕ) = 0 := by
  funext i
  rfl

private theorem jointLast_append_local (S : MixedSpec) (μ : MixedFastIndex S) (m : ℕ) :
    jointLast S (Fin.append μ (fun _ : Fin 1 => m)) = m := by
  unfold jointLast
  rw [show Fin.last (S.left.count + S.right.count) =
    Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1) from rfl, Fin.append_right]

private theorem ser_cf_local {n : ℕ} (s : FastSeries n) : ser (fun μ => cf s μ) = s := by
  ext d
  simp [cf, ser, MvPowerSeries.coeff_apply]

private theorem cf_pow_congr_local {n : ℕ} {φ ψ : FastSeries n} {κ : Fin n → ℕ}
    (h : ∀ ν, ν ≤ κ → cf φ ν = cf ψ ν) (m : ℕ) :
    cf (φ ^ m) κ = cf (ψ ^ m) κ := by
  induction m generalizing κ with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, pow_succ]
      calc
        cf (φ ^ m * φ) κ =
            mixedCoefficientProduct (fun ν => cf (φ ^ m) ν) (fun ν => cf φ ν) κ := by
              rw [← ser_cf_local (φ ^ m), ← ser_cf_local φ]
              exact (mixedCoefficientProduct_eq_cf _ _ κ).symm
        _ = mixedCoefficientProduct (fun ν => cf (ψ ^ m) ν) (fun ν => cf ψ ν) κ :=
              mixedCoefficientProduct_congr (fun ν hν => ih (fun μ hμ =>
                h μ (le_trans hμ hν))) h
        _ = cf (ψ ^ m * ψ) κ := by
              rw [← ser_cf_local (ψ ^ m), ← ser_cf_local ψ]
              exact mixedCoefficientProduct_eq_cf _ _ κ

private theorem cf_scomp_congr_local {n : ℕ} (c : ℕ → ℂ) {φ ψ : FastSeries n}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hψ0 : MvPowerSeries.constantCoeff ψ = 0) {κ : Fin n → ℕ}
    (h : ∀ ν, ν ≤ κ → cf φ ν = cf ψ ν) : cf (scomp c φ) κ = cf (scomp c ψ) κ := by
  let d := Finsupp.equivFunOnFinite.symm κ
  have hd : (⇑d : Fin n → ℕ) = κ := by
    funext i
    simp [d]
  have hD : additiveFastDegree (⇑d) ≤ additiveFastDegree κ := by rw [hd]
  let f : StateSeries n := PowerSeries.mk fun m => MvPowerSeries.C (c m)
  change MvPowerSeries.coeff d (vcomp f φ) = MvPowerSeries.coeff d (vcomp f ψ)
  calc
    MvPowerSeries.coeff d (vcomp f φ) =
        ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) :=
      coeff_vcomp_of_le hφ0 (D := additiveFastDegree κ) hD
    _ = ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          MvPowerSeries.coeff d (PowerSeries.coeff m f * ψ ^ m) := by
      apply Finset.sum_congr rfl
      intro m hm
      simp only [f, PowerSeries.coeff_mk, MvPowerSeries.coeff_C_mul]
      simpa [cf] using congrArg (fun z : ℂ => c m * z) (cf_pow_congr_local h m)
    _ = MvPowerSeries.coeff d (vcomp f ψ) :=
      (coeff_vcomp_of_le hψ0 (D := additiveFastDegree κ) hD).symm

private theorem cf_pow_eq_zero_of_degree_lt {n : ℕ} {φ : FastSeries n}
    (hφ : MvPowerSeries.constantCoeff φ = 0) {κ : Fin n → ℕ} {m : ℕ}
    (hdeg : additiveFastDegree κ < m) : cf (φ ^ m) κ = 0 := by
  let d := Finsupp.equivFunOnFinite.symm κ
  have hdegree : Finsupp.degree (R := ℕ) d = additiveFastDegree κ := by
    simp [d, Finsupp.degree_eq_weight_one, Finsupp.weight_eq_sum, additiveFastDegree]
  have hmorder : (m : ℕ∞) ≤ (φ ^ m).order :=
    MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero m hφ
  have hlt : ((Finsupp.degree (R := ℕ) d : ℕ) : ℕ∞) < (φ ^ m).order := by
    rw [hdegree]
    have hdeg' : ((additiveFastDegree κ : ℕ) : ℕ∞) < (m : ℕ∞) := by
      exact_mod_cast hdeg
    exact hdeg'.trans_le hmorder
  simpa [cf, d] using (MvPowerSeries.coeff_of_lt_order hlt)

private theorem cf_toState_coeff {n : ℕ} (s : FastSeries (n + 1))
    (κ : Fin n → ℕ) (j : ℕ) :
    cf (PowerSeries.coeff j (toState s)) κ =
      cf s (Fin.append κ (fun _ : Fin 1 => j)) := by
  simp only [toState, jser, PowerSeries.coeff_mk]
  exact cf_ser _ _

private theorem equivFunOnFinite_zero_local {n : ℕ} :
    Finsupp.equivFunOnFinite (0 : Fin n →₀ ℕ) = 0 := by
  funext i
  simp

private theorem equivFunOnFinite_symm_zero_local {n : ℕ} :
    Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
  apply Finsupp.equivFunOnFinite.injective
  simp [equivFunOnFinite_zero_local]

private theorem cf_one_local {n : ℕ} (μ : Fin n → ℕ) :
    cf (1 : FastSeries n) μ = if μ = 0 then 1 else 0 := by
  classical
  by_cases hμ : μ = 0
  · subst μ
    unfold cf
    rw [equivFunOnFinite_symm_zero_local, MvPowerSeries.coeff_one]
    simp
  · have hcoe : Finsupp.equivFunOnFinite.symm μ ≠ 0 := by
      intro he
      have hh := congrArg Finsupp.equivFunOnFinite he
      apply hμ
      simpa [equivFunOnFinite_zero_local] using hh
    simp [cf, MvPowerSeries.coeff_one, hμ, hcoe]

private theorem cf_C_local {n : ℕ} (a : ℂ) (μ : Fin n → ℕ) :
    cf (MvPowerSeries.C a : FastSeries n) μ = if μ = 0 then a else 0 := by
  classical
  by_cases hμ : μ = 0
  · subst μ
    unfold cf
    rw [equivFunOnFinite_symm_zero_local, MvPowerSeries.coeff_C]
    simp
  · have hcoe : Finsupp.equivFunOnFinite.symm μ ≠ 0 := by
      intro he
      have hh := congrArg Finsupp.equivFunOnFinite he
      apply hμ
      simpa [equivFunOnFinite_zero_local] using hh
    simp [cf, MvPowerSeries.coeff_C, hμ, hcoe]

private theorem cf_zero_local {n : ℕ} (μ : Fin n → ℕ) :
    cf (0 : FastSeries n) μ = 0 := by
  simp [cf]

private theorem one_apply_local {n : ℕ} (d : Fin n →₀ ℕ) :
    (1 : FastSeries n) d = if d = 0 then 1 else 0 := by
  classical
  change MvPowerSeries.coeff d (1 : MvPowerSeries (Fin n) ℂ) = _
  rw [MvPowerSeries.coeff_one]

private theorem append_one_eq_zero_iff {n : ℕ} (μ : Fin n → ℕ) (j : ℕ) :
    Fin.append μ (fun _ : Fin 1 => j) = 0 ↔ μ = 0 ∧ j = 0 := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h (Fin.castAdd 1 i)
      simpa [Fin.append_left] using hi
    · have hj := congrFun h (Fin.last n)
      rw [show Fin.last n = Fin.natAdd n (0 : Fin 1) from rfl, Fin.append_right] at hj
      exact hj
  · rintro ⟨rfl, rfl⟩
    funext i
    exact Fin.addCases (fun i => by simp [Fin.append_left])
      (fun i => by simp [Fin.append_right]) i

private theorem toState_one {n : ℕ} :
    toState (1 : FastSeries (n + 1)) = 1 := by
  ext j d
  have hcf (s : FastSeries n) :
      cf s (Finsupp.equivFunOnFinite d) = MvPowerSeries.coeff d s := by
    simp [cf]
  rw [← hcf (PowerSeries.coeff j (toState (1 : FastSeries (n + 1)))),
    ← hcf (PowerSeries.coeff j (1 : StateSeries n))]
  rw [cf_toState_coeff]
  rw [PowerSeries.coeff_one]
  by_cases hj : j = 0
  · subst j
    simp [cf_one_local, append_one_eq_zero_iff]
  · simp [cf_one_local, append_one_eq_zero_iff, hj, cf_zero_local]

private theorem toState_pow {n : ℕ} (s : FastSeries (n + 1)) (m : ℕ) :
    toState (s ^ m) = (toState s) ^ m := by
  induction m with
  | zero => simpa using (toState_one (n := n))
  | succ m ih => rw [pow_succ, toState_mul, ih, pow_succ]

private theorem toState_C {n : ℕ} (a : ℂ) :
    toState (MvPowerSeries.C a : FastSeries (n + 1)) =
      PowerSeries.C (MvPowerSeries.C a : FastSeries n) := by
  ext j d
  have hcf (s : FastSeries n) :
      cf s (Finsupp.equivFunOnFinite d) = MvPowerSeries.coeff d s := by
    simp [cf]
  rw [← hcf (PowerSeries.coeff j (toState (MvPowerSeries.C a : FastSeries (n + 1)))),
    ← hcf (PowerSeries.coeff j (PowerSeries.C (MvPowerSeries.C a : FastSeries n)))]
  rw [cf_toState_coeff]
  rw [PowerSeries.coeff_C]
  by_cases hj : j = 0
  · subst j
    simp [cf_C_local, append_one_eq_zero_iff]
  · simp [cf_C_local, append_one_eq_zero_iff, hj, cf_zero_local]

private theorem coeff_joint_C_pow_state {n : ℕ} (a : ℂ)
    (s : FastSeries (n + 1)) (m : ℕ) (κ : Fin n → ℕ) (j : ℕ) :
    MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm (Fin.append κ (fun _ : Fin 1 => j)))
        (MvPowerSeries.C a * s ^ m) =
      a * cf (PowerSeries.coeff j ((toState s) ^ m)) κ := by
  calc
    MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm (Fin.append κ (fun _ : Fin 1 => j)))
        (MvPowerSeries.C a * s ^ m) =
      cf (MvPowerSeries.C a * s ^ m) (Fin.append κ (fun _ : Fin 1 => j)) := rfl
    _ = cf (PowerSeries.coeff j (toState (MvPowerSeries.C a * s ^ m))) κ :=
      (cf_toState_coeff _ _ _).symm
    _ = a * cf (PowerSeries.coeff j ((toState s) ^ m)) κ := by
      rw [toState_mul, toState_C, toState_pow, PowerSeries.coeff_C_mul]
      simp [cf, MvPowerSeries.coeff_C_mul]

/- Proof sketch. Fix `κ` with `B κ < N` and zero the input logarithm above `κ`
(`mixedCoefficientAnalytic_congr`, pointwise in `v`; rows `ν ≤ κ` have `B ν < N`). Each
`v ↦ fastInputLog S ν (x, v)` is analytic at `0` with Taylor coefficients
`fastInputCoeff S x.1 x.2.2 ν m` (it is a power series converging on `‖v‖ < 8 r` by
`R.input_coeff_bound`: `HasFPowerSeriesOnBall` of `FormalMultilinearSeries.ofScalars`, or
`fastInputLog_analytic` plus uniqueness of power series coefficients), so
`taylorSeries (fun ν v => fastInputLog S ν (x, v)) = toState (ser (jointInputArray S x))` on the
relevant rows. By `mixedCoefficientAnalytic_eq_cf` the unit is
`∑_{k ≤ |κ|} cf ((ser b)^k) κ / k!` with `b ν = fastInputLog S ν (x, v)` (constant coefficient
`fastInputLog S 0 (x, v) = 0`, so `exp` derivatives at `0` are `1`); iterate
`taylorSeries_product` on the powers and use `toState_mul` and `coeff_vcomp_of_le` on the joint
side to identify `toState (scomp expCoeff (ser (jointInputArray S x)))`. -/
/-- Below the input cutoff the state Taylor coefficients of the input unit are the
coefficients of `exp H₁` in the joint ring. -/
theorem inputUnit_taylor (S : MixedSpec) (h : S.damped = true) (R : FastChartRoom S) {N : ℕ}
    (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius))
    (κ : MixedFastIndex S) (hB : mixedChartRightCharge S κ < N) (j : ℕ) :
    iteratedDeriv j (fun v => mixedInputUnit (fastInputLog S) x v κ) 0 / (j.factorial : ℂ) =
      cf (PowerSeries.coeff j (inputUnitSer S x)) κ := by
  let U : Set ℂ := Metric.ball 0 (8 * R.stateRadius)
  let A : MixedFastIndex S → ℂ → ℂ := fun μ v =>
    if μ ≤ κ then fastInputLog S μ (x, v) else 0
  let jointA : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℂ := fun ξ =>
    if jointFront S ξ ≤ κ then
      fastInputCoeff S x.1 x.2.2 (jointFront S ξ) (jointLast S ξ) else 0
  let Pwr : ℕ → MixedFastIndex S → ℂ → ℂ := fun m μ v =>
    cf ((ser (fun ν => A ν v)) ^ m) μ
  let Jtr : FastSeries (S.left.count + S.right.count + 1) := ser jointA
  let J : FastSeries (S.left.count + S.right.count + 1) := ser (jointInputArray S x)
  have hzero (v : ℂ) : A 0 v = 0 := by
    simp [A, fastInputLog, fastInputCoeff_zero_local]
  have hfastZero (v : ℂ) :
      MvPowerSeries.constantCoeff (ser (fun ν => A ν v)) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change A 0 v = 0
    exact hzero v
  have hJzero : MvPowerSeries.constantCoeff Jtr = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change jointA (Finsupp.equivFunOnFinite
      (0 : Fin (S.left.count + S.right.count + 1) →₀ ℕ)) = 0
    rw [equivFunOnFinite_zero_local]
    simp [jointA, jointFront_zero_local, jointLast, fastInputCoeff_zero_local]
  have hAOn : ∀ μ, AnalyticOnNhd ℂ (A μ) U := by
    intro μ
    by_cases hμ : μ ≤ κ
    · intro v hv
      have hBμ : mixedChartRightCharge S μ < N :=
        lt_of_le_of_lt (mixedChartCharge_mono S h hμ).2 hB
      have hin := fastInputLog_analytic S h R μ hBμ
      have hv' : ‖v‖ < 8 * R.stateRadius := by
        simpa [U, Metric.mem_ball, dist_eq_norm] using hv
      have hpair : (x, v) ∈
          {y | y.1 ∈ fastBaseDomain S N (4 * R.parameterRadius) ∧
            ‖y.2‖ < 8 * R.stateRadius} := ⟨hx, hv'⟩
      simpa [A, hμ] using (hin (x, v) hpair).curry_right
    · intro v hv
      simpa [A, hμ] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) v)
  have hUzero : (0 : ℂ) ∈ U := by
    simp [U, R.state_positive]
  have hAanalytic (μ : MixedFastIndex S) : AnalyticAt ℂ (A μ) 0 := hAOn μ 0 hUzero
  have hTaylorA : taylorSeries A = toState Jtr := by
    ext m d
    let μ : MixedFastIndex S := Finsupp.equivFunOnFinite d
    simp only [taylorSeries, PowerSeries.coeff_mk, toState, jser, cf, ser,
      MvPowerSeries.coeff_apply]
    change iteratedDeriv m (A μ) 0 / (m.factorial : ℂ) =
      jointA (Fin.append μ (fun _ : Fin 1 => m))
    by_cases hμ : μ ≤ κ
    · have hBμ : mixedChartRightCharge S μ < N :=
        lt_of_le_of_lt (mixedChartCharge_mono S h hμ).2 hB
      have hcoeff := (fastInputLog_taylorData S R x hx μ hBμ).2 m
      simpa [A, jointA, hμ, jointFront_append_local, jointLast_append_local] using hcoeff
    · simp [A, jointA, hμ, jointFront_append_local]
  have hExpTaylor :
      (fun m => iteratedDeriv m Complex.exp 0 / (m.factorial : ℂ)) = expCoeff := by
    funext m
    simp [expCoeff, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
  have hLogZero (v : ℂ) : fastInputLog S 0 (x, v) = 0 := by
    simpa [A] using hzero v
  have hLogSeriesZero (v : ℂ) :
      MvPowerSeries.constantCoeff (ser (fun μ => fastInputLog S μ (x, v))) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change fastInputLog S 0 (x, v) = 0
    exact hLogZero v
  have hLogAgree (v : ℂ) : ∀ μ, μ ≤ κ →
      cf (ser (fun ν => fastInputLog S ν (x, v))) μ =
        cf (ser (fun ν => A ν v)) μ := by
    intro μ hμ
    rw [cf_ser, cf_ser]
    simp [A, hμ]
  have hUnitEq (v : ℂ) :
      mixedInputUnit (fastInputLog S) x v κ =
        cf (scomp expCoeff (ser (fun μ => A μ v))) κ := by
    unfold mixedInputUnit
    calc
      mixedCoefficientAnalytic Complex.exp (fun μ => fastInputLog S μ (x, v)) κ =
          cf (scomp expCoeff
            (ser (fun μ => fastInputLog S μ (x, v)) - MvPowerSeries.C 0)) κ := by
            rw [mixedCoefficientAnalytic_eq_cf, hLogZero v, hExpTaylor]
      _ = cf (scomp expCoeff (ser (fun μ => fastInputLog S μ (x, v)))) κ := by simp
      _ = cf (scomp expCoeff (ser (fun μ => A μ v))) κ :=
            cf_scomp_congr_local expCoeff (hLogSeriesZero v) (hfastZero v) (hLogAgree v)
  have hPowSucc (m : ℕ) (μ : MixedFastIndex S) (v : ℂ) :
      Pwr (m + 1) μ v =
        mixedCoefficientProduct (fun ν => Pwr m ν v) (fun ν => A ν v) μ := by
    let ψ := ser (fun ν => A ν v)
    have hser : ser (fun ν => cf (ψ ^ m) ν) = ψ ^ m := by
      ext d
      simp [cf, ser, MvPowerSeries.coeff_apply]
    change cf (ψ ^ (m + 1)) μ = _
    rw [pow_succ, ← hser]
    exact (mixedCoefficientProduct_eq_cf _ _ μ).symm
  have hPowOn : ∀ m μ, AnalyticOnNhd ℂ (Pwr m μ) U := by
    intro m
    induction m with
    | zero =>
        intro μ
        exact analyticOnNhd_const
    | succ m ih =>
        intro μ
        have heq : Pwr (m + 1) μ =
            fun v => mixedCoefficientProduct (fun ν => Pwr m ν v) (fun ν => A ν v) μ := by
          funext v
          exact hPowSucc m μ v
        rw [heq]
        apply analyticOnNhd_mixedCoefficientProduct
        · intro ν hν
          exact ih ν
        · intro ν hν
          exact hAOn ν
  have hPowTaylor : ∀ m, taylorSeries (Pwr m) = (taylorSeries A) ^ m := by
    intro m
    induction m with
    | zero =>
        ext q d
        by_cases hq : q = 0
        · subst q
          have hindex : Finsupp.equivFunOnFinite d = 0 ↔ d = 0 := by
            constructor
            · intro hd
              apply Finsupp.equivFunOnFinite.injective
              simpa [equivFunOnFinite_zero_local] using hd
            · intro hd
              subst d
              exact equivFunOnFinite_zero_local
          simp [Pwr, taylorSeries, cf_one_local, PowerSeries.coeff_one,
            MvPowerSeries.coeff_one, MvPowerSeries.coeff_apply, ser, hindex]
          rw [one_apply_local]
        · simp [Pwr, taylorSeries, hq, iteratedDeriv_const, PowerSeries.coeff_one,
            MvPowerSeries.coeff_apply, ser]
          change (0 : ℂ) = 0
          rfl
    | succ m ih =>
        have heq : Pwr (m + 1) =
            fun μ v => mixedCoefficientProduct (fun ν => Pwr m ν v) (fun ν => A ν v) μ := by
          funext μ v
          exact hPowSucc m μ v
        rw [heq, taylorSeries_product]
        · rw [ih, pow_succ]
        · intro μ
          exact hPowOn m μ 0 hUzero
        · intro μ
          exact hAOn μ 0 hUzero
  have hUnitPoly (v : ℂ) :
      mixedInputUnit (fastInputLog S) x v κ =
        ∑ m ∈ Finset.range (additiveFastDegree κ + 1), expCoeff m * Pwr m κ v := by
    rw [hUnitEq v]
    change MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ)
      (vcomp (PowerSeries.mk fun m => MvPowerSeries.C (expCoeff m))
        (ser (fun μ => A μ v))) = _
    rw [coeff_vcomp_of_le (hφ := hfastZero v)
      (D := additiveFastDegree κ) (hD := by
        have hd : (⇑(Finsupp.equivFunOnFinite.symm κ) : MixedFastIndex S) = κ := by
          funext i
          simp
        rw [hd])]
    simp [Pwr, PowerSeries.coeff_mk, MvPowerSeries.coeff_C_mul, cf]
  have hUnitFun :
      (fun v => mixedInputUnit (fastInputLog S) x v κ) =
        fun v => ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * Pwr m κ v := by
    funext v
    exact hUnitPoly v
  have hUnitTaylor :
      iteratedDeriv j (fun v => mixedInputUnit (fastInputLog S) x v κ) 0 /
          (j.factorial : ℂ) =
        ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * (iteratedDeriv j (Pwr m κ) 0 / (j.factorial : ℂ)) := by
    rw [hUnitFun, iteratedDeriv_fun_sum]
    · simp_rw [iteratedDeriv_const_mul_field]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro m hm
      ring
    · intro m hm
      have han : AnalyticAt ℂ (Pwr m κ) 0 := hPowOn m κ 0 hUzero
      have hcont : ContDiffAt ℂ j (Pwr m κ) 0 := AnalyticAt.contDiffAt han
      have hconst : ContDiffAt ℂ j (fun _ : ℂ => expCoeff m) 0 := by fun_prop
      simpa using hconst.mul hcont
  have hPowCoeff (m : ℕ) :
      iteratedDeriv j (Pwr m κ) 0 / (j.factorial : ℂ) =
        cf (PowerSeries.coeff j ((taylorSeries A) ^ m)) κ := by
    calc
      iteratedDeriv j (Pwr m κ) 0 / (j.factorial : ℂ) =
          cf (PowerSeries.coeff j (taylorSeries (Pwr m))) κ := by
            simp [taylorSeries, PowerSeries.coeff_mk, cf_ser]
      _ = cf (PowerSeries.coeff j ((taylorSeries A) ^ m)) κ := by rw [hPowTaylor m]
  let ξ := Fin.append κ (fun _ : Fin 1 => j)
  let d := Finsupp.equivFunOnFinite.symm ξ
  have hdegree : additiveFastDegree ξ = additiveFastDegree κ + j := by
    simp [ξ, additiveFastDegree, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hd : (⇑d : Fin (S.left.count + S.right.count + 1) → ℕ) = ξ := by
    funext i
    simp [d]
  have hD : additiveFastDegree (⇑d) ≤ additiveFastDegree κ + j := by
    rw [hd]
    exact hdegree.le
  have hRhsExpand :
      cf (PowerSeries.coeff j (toState (scomp expCoeff Jtr))) κ =
        ∑ m ∈ Finset.range (additiveFastDegree κ + j + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ := by
    rw [cf_toState_coeff]
    change MvPowerSeries.coeff d
      (vcomp (PowerSeries.mk fun m => MvPowerSeries.C (expCoeff m)) Jtr) = _
    rw [coeff_vcomp_of_le (hφ := hJzero) (D := additiveFastDegree κ + j) (hD := hD)]
    simp only [PowerSeries.coeff_mk]
    apply Finset.sum_congr rfl
    intro m hm
    simpa [d, ξ] using coeff_joint_C_pow_state (expCoeff m) Jtr m κ j
  have hPowZero (m : ℕ) (hm : additiveFastDegree κ < m) : Pwr m κ = 0 := by
    funext v
    exact cf_pow_eq_zero_of_degree_lt (hfastZero v) hm
  have hCoeffZero (m : ℕ) (hm : additiveFastDegree κ < m) :
      cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ = 0 := by
    rw [← hTaylorA, ← hPowTaylor m]
    simp only [taylorSeries, PowerSeries.coeff_mk, cf_ser]
    change iteratedDeriv j (Pwr m κ) 0 / (j.factorial : ℂ) = 0
    rw [hPowZero m hm]
    simp
  have hTrim :
      (∑ m ∈ Finset.range (additiveFastDegree κ + j + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ) =
        ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ := by
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun m => expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ)
      (show additiveFastDegree κ + 1 ≤ additiveFastDegree κ + j + 1 by omega)
    have hIco :
        (∑ m ∈ Finset.Ico (additiveFastDegree κ + 1) (additiveFastDegree κ + j + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hmκ : additiveFastDegree κ < m :=
        Nat.lt_of_succ_le (Finset.mem_Ico.mp hm).1
      simp [hCoeffZero m hmκ]
    calc
      _ =
        (∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ) +
          (∑ m ∈ Finset.Ico (additiveFastDegree κ + 1) (additiveFastDegree κ + j + 1),
            expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ) := hsplit.symm
      _ = _ := by rw [hIco, add_zero]
  have hJzeroFull : MvPowerSeries.constantCoeff J = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change jointInputArray S x (Finsupp.equivFunOnFinite
      (0 : Fin (S.left.count + S.right.count + 1) →₀ ℕ)) = 0
    rw [equivFunOnFinite_zero_local]
    simp [jointInputArray, jointFront_zero_local, jointLast, fastInputCoeff_zero_local]
  have hJagree (ξ' : Fin (S.left.count + S.right.count + 1) → ℕ)
      (hξ' : ξ' ≤ ξ) : cf J ξ' = cf Jtr ξ' := by
    rw [cf_ser, cf_ser]
    have hfront : jointFront S ξ' ≤ κ := by
      calc
        jointFront S ξ' ≤ jointFront S ξ := fun i => hξ' (Fin.castAdd 1 i)
        _ = κ := jointFront_append_local S κ j
    simp [J, Jtr, jointA, jointInputArray, hfront]
  have hActual :
      cf (PowerSeries.coeff j (inputUnitSer S x)) κ =
        cf (PowerSeries.coeff j (toState (scomp expCoeff Jtr))) κ := by
    rw [inputUnitSer, cf_toState_coeff, cf_toState_coeff]
    exact cf_scomp_congr_local expCoeff hJzeroFull hJzero (κ := ξ) hJagree
  calc
    iteratedDeriv j (fun v => mixedInputUnit (fastInputLog S) x v κ) 0 /
        (j.factorial : ℂ) =
        ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * cf (PowerSeries.coeff j ((taylorSeries A) ^ m)) κ := by
            rw [hUnitTaylor]
            apply Finset.sum_congr rfl
            intro m hm
            rw [hPowCoeff]
    _ = ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ := by
            rw [hTaylorA]
    _ = cf (PowerSeries.coeff j (toState (scomp expCoeff Jtr))) κ := by
            rw [hRhsExpand, hTrim]
    _ = cf (PowerSeries.coeff j (inputUnitSer S x)) κ := hActual.symm

end Hilbert16.MixedLayers
