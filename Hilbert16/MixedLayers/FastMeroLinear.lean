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
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastAnalyticNorm
import Hilbert16.MixedLayers.FastBetaOutput
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastInputEquation
import Hilbert16.MixedLayers.FastInputNorm
import Hilbert16.MixedLayers.FastJointNorm
import Hilbert16.MixedLayers.FastJointRing
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastLinearNormalization
import Hilbert16.MixedLayers.FastMeroBase
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastNormOps
import Hilbert16.MixedLayers.FastRoomAssembly
import Hilbert16.MixedLayers.FastRoomConstants
import Hilbert16.MixedLayers.FastRoomGap
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ChargeSetsLower
import Hilbert16.MixedLayers.Pending.CompositionSeries
import Hilbert16.MixedLayers.Pending.FastFiberOneSeries
import Hilbert16.MixedLayers.Pending.FastFiberOneZero
import Hilbert16.MixedLayers.Pending.FastInputSeries
import Hilbert16.MixedLayers.Pending.FastSeedSeries
import Hilbert16.MixedLayers.Pending.FastUnitConstants
import Hilbert16.MixedLayers.Pending.ImbalanceGap
import Hilbert16.MixedLayers.Pending.InputUnitTaylor
import Hilbert16.MixedLayers.Pending.JnormFieldDeriv
import Hilbert16.MixedLayers.Pending.JnormMonoSet
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Pending.RoomConstants
import Hilbert16.MixedLayers.Pending.RoomWeights
import Hilbert16.MixedLayers.Pending.SnormCongr
import Hilbert16.MixedLayers.Pending.SnormLeCoeff
import Hilbert16.MixedLayers.Pending.SnormMonoSet
import Hilbert16.MixedLayers.Pending.SnormSub
import Hilbert16.MixedLayers.Pending.SnormTransfer
import Hilbert16.MixedLayers.Pending.SnormVcomp
import Hilbert16.MixedLayers.Pending.VcompC
import Hilbert16.MixedLayers.Pending.VcompCongr
/-!
# The normalized linear fiber in the weighted norm

At a fast weight below the room ratio, the linear logarithm `Δ⁻¹ (b - β)` is
small off balance (division by the lattice gap), so its exponential, the input
unit along the graph, their product and the balanced part of its reciprocal
are perturbations of one. Hence the normalized linear fiber and its reciprocal
have norm at most two on the output quotient.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {S : MixedSpec}

theorem toState_sub {n : ℕ} (s t : FastSeries (n + 1)) :
    toState (s - t) = toState s - toState t := by
  ext m : 1
  rw [map_sub, coeff_toState, coeff_toState, coeff_toState, slice_sub]

theorem toState_one {n : ℕ} : toState (1 : FastSeries (n + 1)) = PowerSeries.C 1 := by
  ext m : 1
  rw [coeff_toState, PowerSeries.coeff_C]
  refine ser_ext fun κ => ?_
  rw [cf_slice, cf_one]
  have key : (Fin.append κ (fun _ : Fin 1 => m) = 0) ↔ (m = 0 ∧ κ = 0) := by
    rw [eq_zero_iff_front_last, append_last, append_castAdd]
  split_ifs with h1 h2 h2
  · rw [cf_one, if_pos (key.mp h1).2]
  · exact absurd (key.mp h1).1 h2
  · subst h2
    rw [cf_one, if_neg]
    intro hκ
    exact h1 (key.mpr ⟨rfl, hκ⟩)
  · rw [cf_zero]

theorem slice_ser_jointInputArray (x : MixedChartParameter S) (m : ℕ) :
    slice m (ser (jointInputArray S x)) = PowerSeries.coeff m (inputSer S x) :=
  ser_ext fun κ => by
    rw [cf_slice, cf_ser, jointInputArray, cf_inputSer]
    unfold jointFront jointLast
    rw [append_castAdd, append_last]

theorem knorm_ser_jointInputArray (x : MixedChartParameter S) (T : Set (MixedFastIndex S))
    (w r : ℝ≥0) : knorm T w r (ser (jointInputArray S x)) = jnorm T w r (inputSer S x) := by
  simp only [knorm, jnorm, slice_ser_jointInputArray]

theorem jointSet_isLowerSet (h : S.damped = true) (N : ℕ) :
    IsLowerSet (leftSet S N ∩ rightSet S N) :=
  (chargeSets_isLowerSet S h N).1.inter (chargeSets_isLowerSet S h N).2

/-- Small multiples of the input target. -/
theorem natCast_mul_roomInputTarget_le (S : MixedSpec) {c : ℕ} (hc : c ≤ 32) :
    (c : ℝ≥0∞) * (roomInputTarget (mixedRoomData S) : ℝ≥0∞) ≤ 1 / 2 := by
  have hnn : (c : ℝ≥0) * roomInputTarget (mixedRoomData S) ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_roomInputTarget]
    have h2 : (1 : ℝ) ≤ 2 ^ (S.left.count + S.right.count) := one_le_pow₀ (by norm_num)
    have hc' : (c : ℝ) ≤ 32 := by exact_mod_cast hc
    have h1 : 1 / (64 * 2 ^ (S.left.count + S.right.count)) ≤ (1 : ℝ) / 64 := by
      gcongr
      linarith
    have h0 : (0 : ℝ) ≤ 1 / (64 * 2 ^ (S.left.count + S.right.count)) := by positivity
    push_cast
    nlinarith
  calc (c : ℝ≥0∞) * (roomInputTarget (mixedRoomData S) : ℝ≥0∞) =
        (((c : ℝ≥0) * roomInputTarget (mixedRoomData S) : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
    _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hnn
    _ = 1 / 2 := by simp

/-- The state derivative of the field along the graph. Source: `08-mixed.tex:878–890`. -/
theorem snorm_fastDerivComposition_le (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N ρ)
    {w q : ℝ≥0} (hq : (q : ℝ) = 2 * w / S.profileRadius) (hqQ : q ≤ roomQ (mixedRoomData S)) :
    snorm (leftSet S N) w (ser (fastDerivComposition S x)) ≤
      (roomGap (mixedRoomData S) : ℝ≥0∞) * roomInputTarget (mixedRoomData S) := by
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hx.2.2.2 hρ
  have hL := (chargeSets_isLowerSet S h N).1
  have hq1 : q < 1 := hqQ.trans_lt (roomQ_lt_one S)
  have hw := room_weights S
  have hc := room_constants S hqQ
  have hb := mero_base h hρ hx hq hqQ
  have hser : ser (fastDerivComposition S x) =
      vcomp (PowerSeries.derivative (fieldSer S x.2.2)) (graphSer S x) :=
    ser_ext fun μ => by rw [cf_ser, fastDerivComposition_series S h x hη μ]
  have hφ : snorm (leftSet S N) w (graphSer S x) ≤ roomStateWeight (mixedRoomData S) :=
    hb.1.trans (by exact_mod_cast hw.2.2.1)
  rw [hser]
  refine (snorm_vcomp_le hL w _ _).trans ?_
  calc _ ≤ jnorm (leftSet S N) w (roomStateWeight (mixedRoomData S))
        (PowerSeries.derivative (fieldSer S x.2.2)) :=
        ENNReal.tsum_le_tsum fun m => by gcongr
    _ ≤ 2 * ((2 / S.stateRadius).toNNReal : ℝ≥0∞) * (S.field.bound.toNNReal : ℝ≥0∞) *
        (((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1) :=
        jnorm_derivative_fieldSer_le S h hη _ w q _ hq hq1 hw.1
    _ ≤ 2 * (S.field.bound.toNNReal : ℝ≥0∞) *
        (((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1) *
        (((2 / S.stateRadius).toNNReal : ℝ≥0∞) + (roomDerivTarget (mixedRoomData S) : ℝ≥0∞)) := by
        rw [mul_add]
        refine le_trans (le_of_eq ?_) le_self_add
        ring
    _ ≤ _ := hc.2.2

/-- The linear logarithm `Δ⁻¹ (b - β)` off balance. Source: `08-mixed.tex:878–890`. -/
theorem snorm_fastLinearLog_le (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N ρ)
    {w q : ℝ≥0} (hq : (q : ℝ) = 2 * w / S.profileRadius) (hqQ : q ≤ roomQ (mixedRoomData S)) :
    snorm (leftSet S N) w (ser (fastLinearLog S x)) ≤
      2 * (roomInputTarget (mixedRoomData S) : ℝ≥0∞) := by
  have hb := mero_base h hρ hx hq hqQ
  have hd := snorm_fastDerivComposition_le h hρ hx hq hqQ
  have hγ := imbalanceGap_pos (mixedRoomData S)
  have hγ0 : roomGap (mixedRoomData S) ≠ 0 := by
    rw [← NNReal.coe_ne_zero, coe_roomGap]
    exact hγ.ne'
  have hcoef : snorm (leftSet S N) w (ser (fastLinearLog S x)) ≤
      ((roomGap (mixedRoomData S))⁻¹ : ℝ≥0) *
        snorm (leftSet S N) w (ser (fastDerivComposition S x) - betaSer S x) := by
    apply snorm_le_of_coeff_le
    intro μ _
    rw [cf_ser, cf_sub', cf_ser, betaSer, cf_ser, NNReal.coe_inv, coe_roomGap]
    unfold fastLinearLog
    split_ifs with hbal
    · rw [norm_zero]
      positivity
    · rw [norm_div, Complex.norm_ratCast, div_eq_inv_mul]
      gcongr
      exact imbalanceGap_le S hbal
  refine hcoef.trans ?_
  calc _ ≤ ((roomGap (mixedRoomData S))⁻¹ : ℝ≥0) *
        ((roomGap (mixedRoomData S) : ℝ≥0∞) * roomInputTarget (mixedRoomData S) +
          (roomGap (mixedRoomData S) : ℝ≥0∞) * roomInputTarget (mixedRoomData S)) := by
        gcongr
        exact (snorm_sub_le _ w _ _).trans (add_le_add hd hb.2.2.2.2.1)
    _ = 2 * (roomInputTarget (mixedRoomData S) : ℝ≥0∞) := by
        rw [← two_mul, ← mul_assoc, ← mul_assoc, mul_comm _ (2 : ℝ≥0∞), mul_assoc 2,
          ← ENNReal.coe_mul, inv_mul_cancel₀ hγ0, ENNReal.coe_one, mul_one]

/-- The unnormalized linear fiber `exp (Δ⁻¹ (b - β))` is a perturbation of one. -/
theorem snorm_fastLinearSeed_sub_le (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N ρ)
    {w q : ℝ≥0} (hq : (q : ℝ) = 2 * w / S.profileRadius) (hqQ : q ≤ roomQ (mixedRoomData S)) :
    snorm (leftSet S N) w (ser (fastLinearSeed S x) - 1) ≤
      4 * (roomInputTarget (mixedRoomData S) : ℝ≥0∞) := by
  have hL := (chargeSets_isLowerSet S h N).1
  have hlog := snorm_fastLinearLog_le h hρ hx hq hqQ
  have hhalf : snorm (leftSet S N) w (ser (fastLinearLog S x)) ≤ 1 / 2 :=
    hlog.trans (by exact_mod_cast natCast_mul_roomInputTarget_le S (c := 2) (by norm_num))
  rw [fastLinearSeed_ser]
  have hc : ∀ j, ‖(fun j : ℕ => 1 / (j.factorial : ℂ)) j‖ ≤ 1 := fun j => by
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j))
      (by positivity)
  have hs := snorm_scomp_sub_le_two hL w hc hhalf
  have h0 : MvPowerSeries.C ((fun j : ℕ => 1 / (j.factorial : ℂ)) 0) =
      (1 : FastSeries (S.left.count + S.right.count)) := by simp
  rw [h0] at hs
  refine hs.trans ?_
  calc 2 * snorm (leftSet S N) w (ser (fastLinearLog S x)) ≤
        2 * (2 * (roomInputTarget (mixedRoomData S) : ℝ≥0∞)) := by gcongr
    _ = 4 * (roomInputTarget (mixedRoomData S) : ℝ≥0∞) := by ring

/-- On the joint quotient the input unit along the graph is the substitution of
the graph into `exp H₁`. -/
theorem fastInputGraph_agree (h : S.damped = true) (R : FastChartRoom S) {N : ℕ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius)) :
    AgreeOn (leftSet S N ∩ rightSet S N) (ser (fastInputGraph S x))
      (vcomp (inputUnitSer S x) (graphSer S x)) := by
  intro μ hμ
  have hJ := jointSet_isLowerSet h N
  rw [cf_ser]
  unfold fastInputGraph
  rw [mixedStateComposition_eq_cf S _ (φ := fun κ => fastGraph S κ x) (fastGraph_zero x)]
  refine AgreeOn.vcomp hJ (fun m κ hκ => ?_) (AgreeOn.refl _ _) μ hμ
  rw [cf_coeff_taylorSeries]
  exact inputUnit_taylor S h R x hx κ hκ.2 m

/-- The input unit along the graph is a perturbation of one on the joint
quotient. -/
theorem snorm_fastInputGraph_sub_le (h : S.damped = true) (R : FastChartRoom S) {N : ℕ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius))
    {w q : ℝ≥0} (hq : (q : ℝ) = 2 * w / S.profileRadius) (hqQ : q ≤ roomQ (mixedRoomData S)) :
    snorm (leftSet S N ∩ rightSet S N) w (ser (fastInputGraph S x) - 1) ≤
      4 * (roomInputTarget (mixedRoomData S) : ℝ≥0∞) := by
  have hρ := R.four_parameter_le
  have hb := mero_base h hρ hx hq hqQ
  have hJ := jointSet_isLowerSet h N
  have hw := room_weights S
  set J := leftSet S N ∩ rightSet S N with hJdef
  set r := roomStateWeight (mixedRoomData S)
  set Ψ := scomp expCoeff (ser (jointInputArray S x)) with hΨ
  have hcongr : snorm J w (ser (fastInputGraph S x) - 1) =
      snorm J w (vcomp (inputUnitSer S x) (graphSer S x) - 1) :=
    snorm_congr fun μ hμ => by rw [cf_sub', cf_sub', fastInputGraph_agree h R hx μ hμ]
  have hid : vcomp (inputUnitSer S x) (graphSer S x) - 1 =
      vcomp (toState (Ψ - 1)) (graphSer S x) := by
    rw [toState_sub, toState_one, vcomp_sub, vcomp_C]
    rfl
  have hφ : snorm J w (graphSer S x) ≤ r :=
    (snorm_mono_set inter_subset_left w _).trans (hb.1.trans (by exact_mod_cast hw.2.2.1))
  have hH : knorm J w r (ser (jointInputArray S x)) ≤ 2 * (roomInputTarget (mixedRoomData S) : ℝ≥0∞) := by
    rw [knorm_ser_jointInputArray]
    exact (jnorm_mono_set inter_subset_right w r _).trans hb.2.2.2.2.2
  have hhalf : knorm J w r (ser (jointInputArray S x)) ≤ 1 / 2 :=
    hH.trans (by exact_mod_cast natCast_mul_roomInputTarget_le S (c := 2) (by norm_num))
  have hc : ∀ j, ‖expCoeff j‖ ≤ 1 := fun j => by
    rw [expCoeff, norm_div, norm_one, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j))
      (by positivity)
  have hk := knorm_scomp_sub_le_two hJ w r hc hhalf
  have h0 : MvPowerSeries.C (expCoeff 0) =
      (1 : FastSeries (S.left.count + S.right.count + 1)) := by simp [expCoeff]
  rw [h0] at hk
  rw [hcongr, hid]
  refine (snorm_vcomp_toState_le hJ (Ψ - 1) hφ).trans (hk.trans ?_)
  calc 2 * knorm J w r (ser (jointInputArray S x)) ≤
        2 * (2 * (roomInputTarget (mixedRoomData S) : ℝ≥0∞)) := by gcongr
    _ = 4 * (roomInputTarget (mixedRoomData S) : ℝ≥0∞) := by ring

/-- Product of two small perturbations of one, in multiples of the input target. -/
theorem mul_add_add_le_roomInputTarget (S : MixedSpec) {a b : ℝ≥0∞} {i j k : ℕ}
    (hijk : i * j ≤ 64 * k)
    (ha : a ≤ (i : ℝ≥0∞) * roomInputTarget (mixedRoomData S))
    (hb : b ≤ (j : ℝ≥0∞) * roomInputTarget (mixedRoomData S)) :
    a * b + a + b ≤ ((i + j + k : ℕ) : ℝ≥0∞) * roomInputTarget (mixedRoomData S) := by
  set e := roomInputTarget (mixedRoomData S) with he
  have hnn : ((i : ℝ≥0) * e) * ((j : ℝ≥0) * e) ≤ (k : ℝ≥0) * e := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have he0 : (0 : ℝ) ≤ e := e.2
    have he1 : (e : ℝ) ≤ 1 / 64 := by
      rw [he, coe_roomInputTarget]
      have h2 : (1 : ℝ) ≤ 2 ^ (S.left.count + S.right.count) := one_le_pow₀ (by norm_num)
      gcongr
      linarith
    have hij : ((i : ℝ) * j) ≤ 64 * k := by exact_mod_cast hijk
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    calc (i : ℝ) * e * (j * e) = (i * j) * e * e := by ring
      _ ≤ (64 * k) * e * e := by gcongr
      _ = k * e * (64 * e) := by ring
      _ ≤ k * e * 1 := by gcongr; linarith
      _ = k * e := mul_one _
  have hab : a * b ≤ (k : ℝ≥0∞) * e :=
    (mul_le_mul' ha hb).trans (by exact_mod_cast hnn)
  calc a * b + a + b ≤ (k : ℝ≥0∞) * e + (i : ℝ≥0∞) * e + (j : ℝ≥0∞) * e :=
        add_le_add (add_le_add hab ha) hb
    _ = ((i + j + k : ℕ) : ℝ≥0∞) * e := by push_cast; ring

theorem natCast_mul_roomInputTarget_le_one (S : MixedSpec) {c : ℕ} (hc : c ≤ 64) :
    (c : ℝ≥0∞) * (roomInputTarget (mixedRoomData S) : ℝ≥0∞) ≤ 1 := by
  have hnn : (c : ℝ≥0) * roomInputTarget (mixedRoomData S) ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_roomInputTarget]
    have h2 : (1 : ℝ) ≤ 2 ^ (S.left.count + S.right.count) := one_le_pow₀ (by norm_num)
    have hc' : (c : ℝ) ≤ 64 := by exact_mod_cast hc
    have h1 : 1 / (64 * 2 ^ (S.left.count + S.right.count)) ≤ (1 : ℝ) / 64 := by
      gcongr
      linarith
    have h0 : (0 : ℝ) ≤ 1 / (64 * 2 ^ (S.left.count + S.right.count)) := by positivity
    push_cast
    nlinarith
  calc (c : ℝ≥0∞) * (roomInputTarget (mixedRoomData S) : ℝ≥0∞) =
        (((c : ℝ≥0) * roomInputTarget (mixedRoomData S) : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hnn
    _ = 1 := ENNReal.coe_one

theorem one_add_mul_roomInputTarget_le_two (S : MixedSpec) {c : ℕ} (hc : c ≤ 64) {a : ℝ≥0∞}
    (ha : a ≤ 1 + (c : ℝ≥0∞) * roomInputTarget (mixedRoomData S)) : a ≤ 2 :=
  calc a ≤ 1 + (c : ℝ≥0∞) * roomInputTarget (mixedRoomData S) := ha
    _ ≤ 1 + 1 := add_le_add le_rfl (natCast_mul_roomInputTarget_le_one S hc)
    _ = 2 := one_add_one_eq_two

/-- The product `Ψ(φ) t₁⁰` is a perturbation of one on the joint quotient. -/
theorem snorm_fastLinearDefect_sub_le (h : S.damped = true) (R : FastChartRoom S) {N : ℕ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius))
    {w q : ℝ≥0} (hq : (q : ℝ) = 2 * w / S.profileRadius) (hqQ : q ≤ roomQ (mixedRoomData S)) :
    snorm (leftSet S N ∩ rightSet S N) w (ser (fastLinearDefect S x) - 1) ≤
      ((9 : ℕ) : ℝ≥0∞) * roomInputTarget (mixedRoomData S) := by
  have hJ := jointSet_isLowerSet h N
  have hser : ser (fastLinearDefect S x) = ser (fastInputGraph S x) * ser (fastLinearSeed S x) :=
    ser_ext fun μ => by rw [cf_ser]; unfold fastLinearDefect; rw [mixedCoefficientProduct_eq_cf]
  rw [hser]
  refine (snorm_mul_sub_one_le hJ w _ _).trans (mul_add_add_le_roomInputTarget S (i := 4) (j := 4)
    (k := 1) (by norm_num) ?_ ?_)
  · exact_mod_cast snorm_fastInputGraph_sub_le h R hx hq hqQ
  · exact_mod_cast (snorm_mono_set inter_subset_left w _).trans
      (snorm_fastLinearSeed_sub_le h R.four_parameter_le hx hq hqQ)

/-- The reciprocal of `Ψ(φ) t₁⁰` on the joint quotient. -/
theorem snorm_fastLinearDefect_inv_sub_le (h : S.damped = true) (R : FastChartRoom S) {N : ℕ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius))
    {w q : ℝ≥0} (hq : (q : ℝ) = 2 * w / S.profileRadius) (hqQ : q ≤ roomQ (mixedRoomData S)) :
    snorm (leftSet S N ∩ rightSet S N) w
        (ser (mixedCoefficientAnalytic (fun z => z⁻¹) (fastLinearDefect S x)) - 1) ≤
      ((18 : ℕ) : ℝ≥0∞) * roomInputTarget (mixedRoomData S) := by
  have hJ := jointSet_isLowerSet h N
  have hd := snorm_fastLinearDefect_sub_le h R hx hq hqQ
  refine (snorm_analytic_inv_sub_le hJ w (fastLinearDefect_zero S x)
    (hd.trans (natCast_mul_roomInputTarget_le S (by norm_num)))).trans ?_
  calc _ ≤ 2 * (((9 : ℕ) : ℝ≥0∞) * roomInputTarget (mixedRoomData S)) := by gcongr
    _ = _ := by push_cast; ring

/-- The balanced reciprocal on the output quotient is controlled by the
reciprocal on the joint quotient: balanced indices of the output quotient lie in
the input quotient. -/
theorem snorm_fastBalancedReciprocal_sub_le (N : ℕ) (x : MixedChartParameter S) (w : ℝ≥0) :
    snorm (leftSet S N) w (ser (fastBalancedReciprocal S x) - 1) ≤
      snorm (leftSet S N ∩ rightSet S N) w
        (ser (mixedCoefficientAnalytic (fun z => z⁻¹) (fastLinearDefect S x)) - 1) := by
  have h := snorm_le_of_coeff_le_of_subset (T := leftSet S N) (T' := leftSet S N ∩ rightSet S N)
    (w := w) (s := ser (fastBalancedReciprocal S x) - 1)
    (t := ser (mixedCoefficientAnalytic (fun z => z⁻¹) (fastLinearDefect S x)) - 1) (K := 1)
    (by
      intro μ hμ hne
      rw [cf_sub', cf_ser, cf_one] at hne ⊢
      rw [cf_sub', cf_ser, cf_one, NNReal.coe_one, one_mul]
      unfold fastBalancedReciprocal at hne ⊢
      by_cases hbal : mixedChartImbalance S μ = 0
      · rw [if_pos hbal]
        refine ⟨⟨hμ, ?_⟩, le_rfl⟩
        have hA : mixedChartLeftCharge S μ < N := hμ
        unfold mixedChartImbalance at hbal
        change mixedChartRightCharge S μ < N
        linarith
      · rw [if_neg hbal] at hne
        have hμ0 : μ ≠ 0 := fun h0 => hbal (h0 ▸ mixedChartImbalance_zero)
        rw [if_neg hμ0, sub_zero] at hne
        exact absurd rfl hne)
  simpa using h

/-- The normalized linear fiber is a perturbation of one on the output quotient. -/
theorem snorm_fastFiberOne_sub_le (h : S.damped = true) (R : FastChartRoom S) {N : ℕ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius))
    {w q : ℝ≥0} (hq : (q : ℝ) = 2 * w / S.profileRadius) (hqQ : q ≤ roomQ (mixedRoomData S)) :
    snorm (leftSet S N) w (ser (fun μ => fastFiberOne S μ x) - 1) ≤
      ((24 : ℕ) : ℝ≥0∞) * roomInputTarget (mixedRoomData S) := by
  have hL := (chargeSets_isLowerSet S h N).1
  rw [fastFiberOne_ser]
  refine (snorm_mul_sub_one_le hL w _ _).trans (mul_add_add_le_roomInputTarget S (i := 4) (j := 18)
    (k := 2) (by norm_num) ?_ ?_)
  · exact_mod_cast snorm_fastLinearSeed_sub_le h R.four_parameter_le hx hq hqQ
  · exact (snorm_fastBalancedReciprocal_sub_le N x w).trans
      (snorm_fastLinearDefect_inv_sub_le h R hx hq hqQ)

/-- The linear fiber of a chart and its reciprocal have norm at most two on the
output quotient. -/
theorem snorm_chartFiberOne_le (h : S.damped = true) (R : FastChartRoom S) {N : ℕ} (hN : 1 ≤ N)
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius))
    {w q : ℝ≥0} (hq : (q : ℝ) = 2 * w / S.profileRadius) (hqQ : q ≤ roomQ (mixedRoomData S)) :
    snorm (leftSet S N) w (ser (fun κ => leftTrunc S N (fastFiber S 1) κ x)) ≤ 2 ∧
      snorm (leftSet S N) w (ser (mixedCoefficientAnalytic (fun z => z⁻¹)
        (fun κ => leftTrunc S N (fastFiber S 1) κ x))) ≤ 2 := by
  have hL := (chargeSets_isLowerSet S h N).1
  have hcongr : snorm (leftSet S N) w (ser (fun κ => leftTrunc S N (fastFiber S 1) κ x) - 1) =
      snorm (leftSet S N) w (ser (fun μ => fastFiberOne S μ x) - 1) :=
    snorm_congr fun μ hμ => by
      rw [cf_sub', cf_sub', cf_ser, cf_ser, leftTrunc_of_lt hμ, fastFiber_one]
  have h1 := snorm_fastFiberOne_sub_le h R hx hq hqQ
  rw [← hcongr] at h1
  have h00 : mixedChartLeftCharge S 0 < N := by
    have : mixedChartLeftCharge S 0 = 0 := by simp [mixedChartLeftCharge, mixedLeftCost]
    rw [this]
    exact_mod_cast hN
  have ha0 : (fun κ => leftTrunc S N (fastFiber S 1) κ x) 0 = 1 := by
    simp only [leftTrunc_of_lt h00, fastFiber_one, fastFiberOne_zero]
  refine ⟨one_add_mul_roomInputTarget_le_two S (c := 24) (by norm_num)
    ((snorm_le_one_add _ w _).trans (by gcongr)), ?_⟩
  have h2 := snorm_analytic_inv_sub_le hL w ha0
    (h1.trans (natCast_mul_roomInputTarget_le S (by norm_num)))
  refine one_add_mul_roomInputTarget_le_two S (c := 48) (by norm_num)
    ((snorm_le_one_add _ w _).trans ?_)
  gcongr
  refine h2.trans ?_
  calc 2 * snorm (leftSet S N) w (ser (fun κ => leftTrunc S N (fastFiber S 1) κ x) - 1) ≤
        2 * (((24 : ℕ) : ℝ≥0∞) * roomInputTarget (mixedRoomData S)) := by gcongr
    _ = ((48 : ℕ) : ℝ≥0∞) * roomInputTarget (mixedRoomData S) := by push_cast; ring

end Hilbert16.MixedLayers
