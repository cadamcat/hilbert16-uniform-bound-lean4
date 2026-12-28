import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastGraphBound
import Hilbert16.MixedLayers.FastJointDefs
import Hilbert16.MixedLayers.FastJointNorm
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastRoomGap
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ChargeSetsLower
import Hilbert16.MixedLayers.Pending.FastInputDivisor
import Hilbert16.MixedLayers.Pending.FastInputSeries
import Hilbert16.MixedLayers.Pending.ImbalanceGap
import Hilbert16.MixedLayers.Pending.JnormAdd
import Hilbert16.MixedLayers.Pending.JnormDegLE
import Hilbert16.MixedLayers.Pending.JnormFieldDeriv
import Hilbert16.MixedLayers.Pending.JnormFieldRow
import Hilbert16.MixedLayers.Pending.JnormMonoSet
import Hilbert16.MixedLayers.Pending.JnormMul
import Hilbert16.MixedLayers.Pending.JnormMulStrict
import Hilbert16.MixedLayers.Pending.SnormLeCoeff
import Hilbert16.MixedLayers.Pending.SnormTransfer
/-!
# The input contraction in the weighted coefficient norm

On the input charge quotient the input equation
`(Δ - c v ∂_v) H = β - g_v - g ∂_v H` has divisors of size at least `m |c| / 2`
in state degree `m ≥ 1`. The state derivative `K = ∂_v H` therefore solves a
contraction: its state row `m` is at most `2 / |c|` times row `m + 1` of
`g_v + g K`. Since the field has no fast constant term, induction on the fast
degree keeps `K` in a small ball of the joint norm. The state-constant row and
the balanced detuning are then read off from row zero of the right side,
dividing by the lattice gap of the imbalance off balance.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable (S : MixedSpec)

/-- The right side `g_v + g ∂_v H` of the input equation. -/
def inputRhsSer (x : MixedChartParameter S) : StateSeries (S.left.count + S.right.count) :=
  PowerSeries.derivative (fieldSer S x.2.2) +
    fieldSer S x.2.2 * PowerSeries.derivative (inputSer S x)

variable {S}

theorem cf_inputSer (x : MixedChartParameter S) (m : ℕ) (μ : MixedFastIndex S) :
    cf (PowerSeries.coeff m (inputSer S x)) μ = fastInputCoeff S x.1 x.2.2 μ m := by
  rw [inputSer, PowerSeries.coeff_mk, cf_ser]

theorem cf_derivative_inputSer (x : MixedChartParameter S) (m : ℕ) (μ : MixedFastIndex S) :
    cf (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) μ =
      ((m : ℂ) + 1) * fastInputCoeff S x.1 x.2.2 μ (m + 1) := by
  rw [PowerSeries.coeff_derivative, cf_mul_natCast_add_one, cf_inputSer, mul_comm]

/-- Coefficient form of the input equation on the input charge quotient.
Source: `08-mixed.tex:857–870`. -/
theorem fastInput_coeff_eq (h : S.damped = true) {N : ℕ} {ρ : ℝ} {x : MixedChartParameter S}
    (hx : x ∈ fastBaseDomain S N ρ) {μ : MixedFastIndex S} (hμ : μ ∈ rightSet S N) (m : ℕ) :
    ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1) * fastInputCoeff S x.1 x.2.2 μ m =
      (if m = 0 then fastBeta S μ x else 0) - cf (PowerSeries.coeff m (inputRhsSer S x)) μ := by
  have hs := fastInput_series S h x hx m μ hμ
  simp only [cf_sub', cf_wderiv, cf_C_mul, imbW, cf_inputSer] at hs
  rw [sub_mul, hs, inputRhsSer, map_add, cf_add', PowerSeries.coeff_derivative,
    cf_mul_natCast_add_one]
  split_ifs with hm
  · rw [betaSer, cf_ser]
    ring
  · have h0 : cf (0 : FastSeries (S.left.count + S.right.count)) μ = 0 := by
      simp [cf]
    rw [h0]
    ring

/-- One step of the input contraction: the state derivative of the input
logarithm is at most `2 / |c|` times the next row of the right side.
Source: `08-mixed.tex:857–870`. -/
theorem fastInput_deriv_coeff_le (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N ρ) {μ : MixedFastIndex S}
    (hμ : μ ∈ rightSet S N) (m : ℕ) :
    ‖cf (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) μ‖ ≤
      2 / ‖x.1‖ * ‖cf (PowerSeries.coeff (m + 1) (inputRhsSer S x)) μ‖ := by
  have heq := fastInput_coeff_eq h hx hμ (m + 1)
  rw [if_neg (Nat.succ_ne_zero m), zero_sub] at heq
  have hdiv := fastInput_divisor S h hx hμ (m := m + 1) (by omega)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc : 0 < ‖x.1‖ := by linarith [hx.1]
  have hnorm : ‖(mixedChartImbalance S μ : ℂ) - ((m + 1 : ℕ) : ℂ) * x.1‖ *
      ‖fastInputCoeff S x.1 x.2.2 μ (m + 1)‖ =
        ‖cf (PowerSeries.coeff (m + 1) (inputRhsSer S x)) μ‖ := by
    rw [← norm_mul, heq, norm_neg]
  rw [cf_derivative_inputSer, norm_mul]
  have hm1 : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
    rw [show ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast
    ring
  rw [hm1, div_mul_eq_mul_div, le_div_iff₀ hc]
  push_cast at hdiv hnorm
  have hH := norm_nonneg (fastInputCoeff S x.1 x.2.2 μ (m + 1))
  nlinarith [mul_le_mul_of_nonneg_right hdiv hH]

/-- Row-wise contraction in the weighted norm on a set of the input quotient. -/
theorem snorm_derivative_inputSer_le (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N ρ) {T : Set (MixedFastIndex S)}
    (hT : T ⊆ rightSet S N) (w : ℝ≥0) (m : ℕ) :
    snorm T w (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) ≤
      ((1 / 32 : ℝ≥0) : ℝ≥0∞) * snorm T w (PowerSeries.coeff (m + 1) (inputRhsSer S x)) := by
  apply snorm_le_of_coeff_le
  intro μ hμ
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc : 64 ≤ ‖x.1‖ := by linarith [hx.1]
  refine (fastInput_deriv_coeff_le h hx (hT hμ) m).trans ?_
  have h32 : 2 / ‖x.1‖ ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  push_cast
  exact mul_le_mul_of_nonneg_right h32 (norm_nonneg _)

/-- Shifting a row bound by one state degree in the joint norm. -/
theorem jnorm_shift_le (T : Set (MixedFastIndex S)) (w r : ℝ≥0) {K : ℝ≥0}
    {f g : StateSeries (S.left.count + S.right.count)}
    (hfg : ∀ m, snorm T w (PowerSeries.coeff m f) ≤ K * snorm T w (PowerSeries.coeff (m + 1) g)) :
    jnorm T w r f * r ≤ K * jnorm T w r g := by
  unfold jnorm
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' m : ℕ, (K : ℝ≥0∞) *
        (snorm T w (PowerSeries.coeff (m + 1) g) * (r : ℝ≥0∞) ^ (m + 1)) := by
      refine ENNReal.tsum_le_tsum fun m => ?_
      rw [pow_succ, ← mul_assoc, ← mul_assoc]
      gcongr
      rw [mul_comm (K : ℝ≥0∞)] at *
      exact hfg m |>.trans_eq (mul_comm _ _)
    _ = (K : ℝ≥0∞) * ∑' m : ℕ, snorm T w (PowerSeries.coeff (m + 1) g) * (r : ℝ≥0∞) ^ (m + 1) :=
      ENNReal.tsum_mul_left
    _ ≤ (K : ℝ≥0∞) * ∑' m : ℕ, snorm T w (PowerSeries.coeff m g) * (r : ℝ≥0∞) ^ m := by
      exact mul_le_mul_of_nonneg_left (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective
        (fun m => snorm T w (PowerSeries.coeff m g) * (r : ℝ≥0∞) ^ m)) (zero_le)
    _ = ∑' m : ℕ, (K : ℝ≥0∞) * (snorm T w (PowerSeries.coeff m g) * (r : ℝ≥0∞) ^ m) :=
      ENNReal.tsum_mul_left.symm

/-- The state derivative of the input logarithm stays in a small ball of the
joint norm on the input quotient, and the right side of the input equation is
correspondingly small. Source: `08-mixed.tex:857–870`. -/
theorem fastInput_jnorm_le (h : S.damped = true) {N : ℕ} {ρ : ℝ} (hρ : ρ ≤ S.parameterRadius)
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N ρ) {w q r ε : ℝ≥0}
    (hq : (q : ℝ) = 2 * w / S.profileRadius) (hq1 : q < 1)
    (hr : ((2 / S.stateRadius).toNNReal : ℝ≥0∞) * r ≤ 1 / 4) (hr0 : r ≠ 0)
    (hsmall : 2 * (S.field.bound.toNNReal : ℝ≥0∞) *
      (((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1) *
        (((2 / S.stateRadius).toNNReal : ℝ≥0∞) + ε) ≤ 32 * r * ε) :
    jnorm (rightSet S N) w r (PowerSeries.derivative (inputSer S x)) ≤ ε ∧
      jnorm (rightSet S N) w r (inputRhsSer S x) ≤
        2 * (S.field.bound.toNNReal : ℝ≥0∞) *
          (((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1) *
            (((2 / S.stateRadius).toNNReal : ℝ≥0∞) + ε) := by
  set T := rightSet S N with hTdef
  have hT : IsLowerSet T := (chargeSets_isLowerSet S h N).2
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hx.2.2.2 hρ
  set B : ℝ≥0∞ := (S.field.bound.toNNReal : ℝ≥0∞) with hB
  set σ : ℝ≥0∞ := ((2 / S.stateRadius).toNNReal : ℝ≥0∞) with hσ
  set δ : ℝ≥0∞ := ((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1 with hδ
  set K := PowerSeries.derivative (inputSer S x) with hK
  have hr2 : σ * r ≤ 1 / 2 := hr.trans (by norm_num)
  have hG : ∀ T' : Set (MixedFastIndex S), jnorm T' w r (fieldSer S x.2.2) ≤ 2 * B * δ :=
    fun T' => jnorm_fieldSer_le S h hη T' w q r hq hq1 hr2
  have hG' : ∀ T' : Set (MixedFastIndex S),
      jnorm T' w r (PowerSeries.derivative (fieldSer S x.2.2)) ≤ 2 * σ * B * δ :=
    fun T' => jnorm_derivative_fieldSer_le S h hη T' w q r hq hq1 hr
  have hrhs : ∀ (T' : Set (MixedFastIndex S)) (a : ℝ≥0∞),
      jnorm T' w r (fieldSer S x.2.2) * a ≤ 2 * B * δ * a →
      2 * σ * B * δ + 2 * B * δ * a = 2 * B * δ * (σ + a) := fun _ _ _ => by ring
  have hmain : jnorm T w r K ≤ ε := by
    apply jnorm_le_of_degLE
    intro D
    induction D with
    | zero =>
        have h0 : ∀ m, snorm (degLE T 0) w (PowerSeries.coeff m K) = 0 := by
          intro m
          have hle := snorm_le_of_coeff_le (T := degLE T 0) (w := w)
            (s := PowerSeries.coeff m K) (t := PowerSeries.coeff m K) (K := 0) (by
              intro μ hμ
              have hμ0 : μ = 0 := by
                funext i
                have hsum : additiveFastDegree μ = 0 := Nat.le_zero.mp hμ.2
                exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
              rw [hμ0, hK, cf_derivative_inputSer, fastInputCoeff_zero]
              simp)
          simpa using hle
        simp [jnorm, h0]
    | succ D ih =>
        have hsub : degLE T (D + 1) ⊆ rightSet S N := fun μ hμ => hμ.1
        have hshift := jnorm_shift_le (degLE T (D + 1)) w r (f := K) (g := inputRhsSer S x)
          (fun m => snorm_derivative_inputSer_le h hx hsub w m)
        have hX : jnorm (degLE T (D + 1)) w r (inputRhsSer S x) ≤ 2 * B * δ * (σ + ε) := by
          calc
            _ ≤ jnorm (degLE T (D + 1)) w r (PowerSeries.derivative (fieldSer S x.2.2)) +
                jnorm (degLE T (D + 1)) w r (fieldSer S x.2.2 * K) := jnorm_add_le _ _ _ _ _
            _ ≤ 2 * σ * B * δ + jnorm (degLE T (D + 1)) w r (fieldSer S x.2.2) *
                jnorm (degLE T D) w r K := by
              gcongr
              · exact hG' _
              · exact jnorm_mul_le_strict hT w r (coeff_zero_fieldSer S x.2.2) K D
            _ ≤ 2 * σ * B * δ + 2 * B * δ * ε := by
              gcongr
              · exact hG _
            _ = 2 * B * δ * (σ + ε) := by ring
        have hfin : jnorm (degLE T (D + 1)) w r K * r ≤ ε * r := by
          calc
            _ ≤ ((1 / 32 : ℝ≥0) : ℝ≥0∞) * jnorm (degLE T (D + 1)) w r (inputRhsSer S x) :=
              hshift
            _ ≤ ((1 / 32 : ℝ≥0) : ℝ≥0∞) * (32 * r * ε) := by gcongr; exact hX.trans hsmall
            _ = ε * r := by
              rw [← mul_assoc, ← mul_assoc]
              have : ((1 / 32 : ℝ≥0) : ℝ≥0∞) * 32 = 1 := by
                rw [show (32 : ℝ≥0∞) = ((32 : ℝ≥0) : ℝ≥0∞) by norm_cast, ← ENNReal.coe_mul]
                norm_num
              rw [this, one_mul, mul_comm]
        exact (ENNReal.mul_le_mul_iff_left (by exact_mod_cast hr0) ENNReal.coe_ne_top).mp hfin
  refine ⟨hmain, ?_⟩
  calc
    _ ≤ jnorm T w r (PowerSeries.derivative (fieldSer S x.2.2)) +
        jnorm T w r (fieldSer S x.2.2 * K) := jnorm_add_le _ _ _ _ _
    _ ≤ 2 * σ * B * δ + jnorm T w r (fieldSer S x.2.2) * jnorm T w r K := by
      gcongr
      · exact hG' _
      · exact jnorm_mul_le hT w r _ K
    _ ≤ 2 * σ * B * δ + 2 * B * δ * ε := by
      gcongr
      · exact hG _
    _ = 2 * B * δ * (σ + ε) := by ring

/-- The state-constant row of the input logarithm off balance: division by the
imbalance, which is at least the lattice gap. Source: `08-mixed.tex:857–870`. -/
theorem fastInputCoeff_zero_le (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N ρ) {μ : MixedFastIndex S}
    (hμ : μ ∈ rightSet S N) :
    ‖fastInputCoeff S x.1 x.2.2 μ 0‖ ≤
      (imbalanceGap (mixedRoomData S))⁻¹ * ‖cf (PowerSeries.coeff 0 (inputRhsSer S x)) μ‖ := by
  have hγ := imbalanceGap_pos (mixedRoomData S)
  by_cases hbal : mixedChartImbalance S μ = 0
  · rw [fastInputCoeff_balanced_zero x.1 x.2.2 hbal, norm_zero]
    positivity
  have heq := fastInput_coeff_eq h hx hμ 0
  have hβ : fastBeta S μ x = 0 := by simp [fastBeta, hbal]
  rw [if_pos rfl, hβ, zero_sub, Nat.cast_zero, zero_mul, sub_zero] at heq
  have hnorm : |(mixedChartImbalance S μ : ℝ)| * ‖fastInputCoeff S x.1 x.2.2 μ 0‖ =
      ‖cf (PowerSeries.coeff 0 (inputRhsSer S x)) μ‖ := by
    rw [← Complex.norm_ratCast, ← norm_mul, heq, norm_neg]
  have hgap := imbalanceGap_le S hbal
  rw [← hnorm, ← mul_assoc]
  have hH := norm_nonneg (fastInputCoeff S x.1 x.2.2 μ 0)
  have : 1 ≤ (imbalanceGap (mixedRoomData S))⁻¹ * |(mixedChartImbalance S μ : ℝ)| := by
    rw [inv_mul_eq_div, le_div_iff₀ hγ, one_mul]
    exact hgap
  nlinarith

/-- The balanced detuning on the output quotient is row zero of the right side
of the input equation, and it lives on the input quotient.
Source: `08-mixed.tex:871–877`. -/
theorem fastBeta_le (h : S.damped = true) {N : ℕ} {ρ : ℝ} {x : MixedChartParameter S}
    (hx : x ∈ fastBaseDomain S N ρ) {μ : MixedFastIndex S} (hA : μ ∈ leftSet S N) :
    ‖fastBeta S μ x‖ ≤ ‖cf (PowerSeries.coeff 0 (inputRhsSer S x)) μ‖ ∧
      (fastBeta S μ x ≠ 0 → μ ∈ rightSet S N) := by
  by_cases hb : μ ≠ 0 ∧ mixedChartImbalance S μ = 0
  · have hB : μ ∈ rightSet S N := by
      have hA' : mixedChartLeftCharge S μ < N := hA
      have h0 := hb.2
      unfold mixedChartImbalance at h0
      change mixedChartRightCharge S μ < N
      linarith
    have heq := fastInput_coeff_eq h hx hB 0
    rw [if_pos rfl, hb.2, Nat.cast_zero, zero_mul, Rat.cast_zero, sub_zero, zero_mul] at heq
    have hβ : fastBeta S μ x = cf (PowerSeries.coeff 0 (inputRhsSer S x)) μ := by
      linear_combination -heq
    exact ⟨hβ ▸ le_rfl, fun _ => hB⟩
  · have hβ : fastBeta S μ x = 0 := by simp only [fastBeta, if_neg hb]
    rw [hβ, norm_zero]
    exact ⟨norm_nonneg _, fun h0 => (h0 rfl).elim⟩

/-- The state-constant row of the input logarithm in the weighted norm. -/
theorem snorm_inputSer_zero_le (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N ρ) (w r : ℝ≥0) :
    snorm (rightSet S N) w (PowerSeries.coeff 0 (inputSer S x)) ≤
      (((imbalanceGap (mixedRoomData S)).toNNReal)⁻¹ : ℝ≥0) *
        jnorm (rightSet S N) w r (inputRhsSer S x) := by
  have hγ := imbalanceGap_pos (mixedRoomData S)
  calc
    _ ≤ (((imbalanceGap (mixedRoomData S)).toNNReal)⁻¹ : ℝ≥0) *
        snorm (rightSet S N) w (PowerSeries.coeff 0 (inputRhsSer S x)) := by
      apply snorm_le_of_coeff_le
      intro μ hμ
      rw [cf_inputSer]
      refine (fastInputCoeff_zero_le h hx hμ).trans_eq ?_
      rw [NNReal.coe_inv, Real.coe_toNNReal _ hγ.le]
    _ ≤ _ := by
      gcongr
      simpa using snorm_coeff_le_jnorm (rightSet S N) w r (inputRhsSer S x) 0

/-- The balanced detuning in the weighted norm on the output quotient. -/
theorem snorm_betaSer_le (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N ρ) (w r : ℝ≥0) :
    snorm (leftSet S N) w (betaSer S x) ≤ jnorm (rightSet S N) w r (inputRhsSer S x) := by
  calc
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * snorm (rightSet S N) w (PowerSeries.coeff 0 (inputRhsSer S x)) := by
      apply snorm_le_of_coeff_le_of_subset
      intro μ hμ hne
      rw [betaSer, cf_ser] at hne ⊢
      have hb := fastBeta_le h hx hμ
      exact ⟨hb.2 hne, by simpa using hb.1⟩
    _ ≤ _ := by
      rw [ENNReal.coe_one, one_mul]
      simpa using snorm_coeff_le_jnorm (rightSet S N) w r (inputRhsSer S x) 0

/-- The joint norm of the input logarithm from its state-constant row and its
state derivative. -/
theorem jnorm_inputSer_le (x : MixedChartParameter S) (T : Set (MixedFastIndex S))
    (w r : ℝ≥0) :
    jnorm T w r (inputSer S x) ≤ snorm T w (PowerSeries.coeff 0 (inputSer S x)) +
      r * jnorm T w r (PowerSeries.derivative (inputSer S x)) := by
  unfold jnorm
  rw [tsum_eq_zero_add' ENNReal.summable, pow_zero, mul_one, ← ENNReal.tsum_mul_left]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun m => ?_)
  have hle : snorm T w (PowerSeries.coeff (m + 1) (inputSer S x)) ≤
      snorm T w (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) := by
    refine (snorm_le_of_coeff_le (K := 1) ?_).trans (by rw [ENNReal.coe_one, one_mul])
    intro μ _
    rw [cf_inputSer, cf_derivative_inputSer, norm_mul, NNReal.coe_one, one_mul]
    have hm : (1 : ℝ) ≤ ‖((m : ℂ) + 1)‖ := by
      rw [show ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos m
    nlinarith [norm_nonneg (fastInputCoeff S x.1 x.2.2 μ (m + 1))]
  calc
    _ = snorm T w (PowerSeries.coeff (m + 1) (inputSer S x)) * ((r : ℝ≥0∞) ^ m * r) := by
      ring
    _ ≤ snorm T w (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) *
        ((r : ℝ≥0∞) ^ m * r) := by gcongr
    _ = _ := by ring

end Hilbert16.MixedLayers
