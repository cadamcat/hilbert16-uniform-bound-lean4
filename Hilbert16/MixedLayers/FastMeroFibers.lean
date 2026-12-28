import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastGraphBound
import Hilbert16.MixedLayers.FastInputNorm
import Hilbert16.MixedLayers.FastJointNorm
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastMeroBase
import Hilbert16.MixedLayers.FastMeroConstant
import Hilbert16.MixedLayers.FastMeroLinear
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastRoomAssembly
import Hilbert16.MixedLayers.FastRoomConstants
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ChargeSetsLower
import Hilbert16.MixedLayers.Pending.FastFiberFactor
import Hilbert16.MixedLayers.Pending.FiberCompositionSeries
import Hilbert16.MixedLayers.Pending.FieldRowNorm
import Hilbert16.MixedLayers.Pending.KnormFiberSer
import Hilbert16.MixedLayers.Pending.KnormLiftF
import Hilbert16.MixedLayers.Pending.KnormVcomp
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Pending.ReducedFiberFormula
import Hilbert16.MixedLayers.Pending.RoomConstants
import Hilbert16.MixedLayers.Pending.RoomWeights
import Hilbert16.MixedLayers.Pending.SnormCongr
import Hilbert16.MixedLayers.Pending.SnormLeCoeff
import Hilbert16.MixedLayers.Pending.SnormMul
/-!
# The output fibers in the weighted norm

A fiber of order `m ≥ 2` is the linear fiber times the reduced fiber, which
divides the order-`m` coefficient of `g(X, Y, φ + Σ_{k < m} t_k u^k)` by a
divisor of size at least the pole margin. Weighting the fiber variable by a
small `ρ` adapted to the lower fibers keeps the substitution inside the field
room, so the coefficient costs a factor `ρ^{-m}`, polynomial in the lower
fibers.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {S : MixedSpec}

theorem snorm_ser_zero {n : ℕ} (T : Set (Fin n → ℕ)) (w : ℝ≥0) :
    snorm T w (ser (fun _ => (0 : ℂ))) = 0 := by
  have : ser (fun _ : Fin n → ℕ => (0 : ℂ)) = 0 := ser_ext fun μ => by rw [cf_ser]; simp [cf]
  rw [this]
  simp [snorm]

theorem inv_one_sub_le_two {x : ℝ≥0∞} (hx : x ≤ 1 / 2) : (1 - x)⁻¹ ≤ 2 := by
  have : (1 : ℝ≥0∞) / 2 ≤ 1 - x := by
    rw [ENNReal.le_sub_iff_add_le_right (ne_of_lt (hx.trans_lt (by norm_num)))
      (hx.trans (by norm_num))]
    calc (1 : ℝ≥0∞) / 2 + x ≤ 1 / 2 + 1 / 2 := by gcongr
      _ = 1 := ENNReal.add_halves 1
  calc (1 - x)⁻¹ ≤ ((1 : ℝ≥0∞) / 2)⁻¹ := ENNReal.inv_le_inv.mpr this
    _ = 2 := by simp

/-- The order-`m` substitution coefficient: with fiber weight `ρ` small for the
lower fibers it is at most `32 εg ρ^{-m}`. Source: `08-mixed.tex:891–917`. -/
theorem snorm_fiberComposition_le (h : S.damped = true) (R : FastChartRoom S) {N : ℕ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius))
    {w q : ℝ≥0} (hq : (q : ℝ) = 2 * w / S.profileRadius) (hqQ : q ≤ roomQ (mixedRoomData S))
    (m : ℕ) {P : ℝ≥0}
    (hP : ∀ k, 1 ≤ k → k < m →
      snorm (leftSet S N) w (ser (fun κ => leftTrunc S N (fastFiber S k) κ x)) ≤ P) :
    snorm (leftSet S N) w (ser (fun ν => mixedFiberComposition S (mixedChartField S x.2.2)
        (fun κ => leftTrunc S N (fastGraph S) κ x)
        (fun l κ => if l < m then leftTrunc S N (fastFiber S l) κ x else 0) m ν)) ≤
      ((32 * roomGraphTarget (mixedRoomData S) *
        (1 + 4 * (2 / S.stateRadius).toNNReal * (1 + m * P)) ^ m : ℝ≥0) : ℝ≥0∞) := by
  set σ : ℝ≥0 := (2 / S.stateRadius).toNNReal with hσ
  set Λ : ℝ≥0 := 1 + 4 * σ * (1 + m * P) with hΛ
  have hΛ1 : 1 ≤ Λ := le_add_of_nonneg_right zero_le
  have hΛ0 : Λ ≠ 0 := (lt_of_lt_of_le one_pos hΛ1).ne'
  set ρ : ℝ≥0 := Λ⁻¹ with hρ
  have hρ1 : ρ ≤ 1 := inv_le_one_of_one_le₀ hΛ1
  have hρΛ : ρ * Λ = 1 := inv_mul_cancel₀ hΛ0
  have hρpar := R.four_parameter_le
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hx.2.2.2 hρpar
  have hL := (chargeSets_isLowerSet S h N).1
  have hq1 : q < 1 := hqQ.trans_lt (roomQ_lt_one S)
  have hb := mero_base h hρpar hx hq hqQ
  have hc := room_constants S hqQ
  have hw := room_weights S
  set φL : MixedFastIndex S → ℂ := fun κ => leftTrunc S N (fastGraph S) κ x with hφL
  set tM : ℕ → MixedFastIndex S → ℂ :=
    fun l κ => if l < m then leftTrunc S N (fastFiber S l) κ x else 0 with htM
  have hφ0 : φL 0 = 0 := by
    simp only [hφL, leftTrunc]
    split_ifs
    · exact fastGraph_zero x
    · rfl
  set G := taylorSeries (mixedChartField S x.2.2) with hG
  set V := vcomp (liftS G) (fiberSer φL tM) with hV
  have hser : ser (fun ν => mixedFiberComposition S (mixedChartField S x.2.2) φL tM m ν) =
      slice m V :=
    ser_ext fun ν => by rw [cf_ser, mixedFiberComposition_eq_cf S _ hφ0 tM m ν, cf_slice]
  rw [hser]
  -- the norm of the substituted joint series
  set X : ℝ≥0 := roomGraphTarget (mixedRoomData S) + m * P * ρ with hX
  have hΦ : knorm (leftSet S N) w ρ (fiberSer φL tM) ≤ X := by
    rw [knorm_fiberSer]
    have h1 : snorm (leftSet S N) w (ser φL) ≤ roomGraphTarget (mixedRoomData S) := by
      refine le_of_eq_of_le (snorm_congr fun μ hμ => ?_) hb.1
      rw [cf_ser, cf_graphSer, hφL]
      simp only [leftTrunc_of_lt hμ]
      rfl
    have h2 : ∑' k : ℕ, snorm (leftSet S N) w (ser (tM (k + 1))) * (ρ : ℝ≥0∞) ^ (k + 1) ≤
        (m : ℝ≥0∞) * P * ρ := by
      calc _ ≤ ∑' k : ℕ, (if k + 1 < m then (P : ℝ≥0∞) * ρ else 0) := by
            refine ENNReal.tsum_le_tsum fun k => ?_
            by_cases hk : k + 1 < m
            · rw [if_pos hk]
              have ht : tM (k + 1) = fun κ => leftTrunc S N (fastFiber S (k + 1)) κ x := by
                funext κ; simp [htM, hk]
              rw [ht]
              gcongr
              · exact hP (k + 1) (by omega) hk
              · calc (ρ : ℝ≥0∞) ^ (k + 1) ≤ (ρ : ℝ≥0∞) ^ 1 :=
                      pow_le_pow_of_le_one zero_le (by exact_mod_cast hρ1) (by omega)
                  _ = ρ := pow_one _
            · rw [if_neg hk]
              have ht : tM (k + 1) = fun _ => 0 := by funext κ; simp [htM, hk]
              rw [ht, snorm_ser_zero, zero_mul]
        _ = ∑ k ∈ Finset.range (m - 1), (P : ℝ≥0∞) * ρ := by
            rw [tsum_eq_sum (s := Finset.range (m - 1)) (fun k hk => by
              rw [Finset.mem_range] at hk; rw [if_neg (by omega)])]
            exact Finset.sum_congr rfl fun k hk => by
              rw [Finset.mem_range] at hk; rw [if_pos (by omega)]
        _ = ((m - 1 : ℕ) : ℝ≥0∞) * (P * ρ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (m : ℝ≥0∞) * P * ρ := by
            rw [mul_assoc]
            gcongr
            exact_mod_cast Nat.sub_le m 1
    calc _ ≤ (roomGraphTarget (mixedRoomData S) : ℝ≥0∞) + (m : ℝ≥0∞) * P * ρ := add_le_add h1 h2
      _ = X := by rw [hX]; push_cast; rfl
  have hσX : σ * X ≤ 1 / 2 := by
    have h1 : σ * roomGraphTarget (mixedRoomData S) ≤ 1 / 4 := by
      have := hw.2.1
      rw [show (1 : ℝ≥0∞) / 4 = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by simp] at this
      exact_mod_cast this
    have h2 : σ * (m * P * ρ) ≤ 1 / 4 := by
      rw [← NNReal.coe_le_coe]
      have hΛr : (Λ : ℝ) = 1 + 4 * σ * (1 + m * P) := by rw [hΛ]; push_cast; ring
      have hΛpos : (0 : ℝ) < Λ := by exact_mod_cast pos_of_ne_zero hΛ0
      have hρr : (ρ : ℝ) = (Λ : ℝ)⁻¹ := by rw [hρ, NNReal.coe_inv]
      push_cast
      rw [hρr, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ hΛpos, hΛr]
      have hσ0 : (0 : ℝ) ≤ σ := σ.2
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hP0 : (0 : ℝ) ≤ P := P.2
      nlinarith [mul_nonneg hσ0 (mul_nonneg hm0 hP0)]
    calc σ * X = σ * roomGraphTarget (mixedRoomData S) + σ * (m * P * ρ) := by rw [hX, mul_add]
      _ ≤ 1 / 4 + 1 / 4 := add_le_add h1 h2
      _ = 1 / 2 := by norm_num
  have hknorm : knorm (leftSet S N) w ρ V ≤ 32 * (roomGraphTarget (mixedRoomData S) : ℝ≥0∞) := by
    refine (knorm_vcomp_le hL w ρ (liftS G) (fiberSer φL tM)).trans ?_
    set B : ℝ≥0∞ := (S.field.bound.toNNReal : ℝ≥0∞)
    set δA : ℝ≥0∞ := ((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1
    calc _ ≤ ∑' j : ℕ, B * δA * ((σ * X : ℝ≥0) : ℝ≥0∞) ^ j := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          rw [coeff_liftS, knorm_liftF, hG, coeff_taylorSeries_mixedChartField h hη j]
          calc _ ≤ B * (σ : ℝ≥0∞) ^ j * δA * (X : ℝ≥0∞) ^ j :=
                mul_le_mul' (snorm_fieldSer_le S h hη _ w q hq hq1 j) (pow_le_pow_left₀ zero_le hΦ j)
            _ = _ := by push_cast; rw [mul_pow]; ring
      _ = B * δA * (1 - ((σ * X : ℝ≥0) : ℝ≥0∞))⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ ≤ B * δA * 2 := by
          gcongr
          refine inv_one_sub_le_two ?_
          rw [show (1 : ℝ≥0∞) / 2 = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by simp]
          exact_mod_cast hσX
      _ = 2 * B * δA := by ring
      _ ≤ 32 * (roomGraphTarget (mixedRoomData S) : ℝ≥0∞) := hc.1
  have hslice := (snorm_slice_le (leftSet S N) w ρ V m).trans hknorm
  calc snorm (leftSet S N) w (slice m V) =
        snorm (leftSet S N) w (slice m V) * (ρ : ℝ≥0∞) ^ m * (Λ : ℝ≥0∞) ^ m := by
        rw [mul_assoc, ← mul_pow, ← ENNReal.coe_mul, hρΛ, ENNReal.coe_one, one_pow, mul_one]
    _ ≤ 32 * (roomGraphTarget (mixedRoomData S) : ℝ≥0∞) * (Λ : ℝ≥0∞) ^ m := by gcongr
    _ = _ := by push_cast; rfl

/-- One step of the fiber recursion: a fiber of order `m ≥ 2` is bounded by
`128 εg δ⁻¹ Λ^m` with `Λ = 1 + 4 σ (1 + m P)` and `P` a bound of the lower
fibers. Source: `08-mixed.tex:891–917`. -/
theorem snorm_chartFiber_step (h : S.damped = true) (R : FastChartRoom S) {N M : ℕ} (hN : 1 ≤ N)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius))
    {δ : ℝ} (hδ : 0 < δ) (hmargin : mixedChartPoleMargin S M x δ)
    {w q : ℝ≥0} (hq : (q : ℝ) = 2 * w / S.profileRadius) (hqQ : q ≤ roomQ (mixedRoomData S))
    {m : ℕ} (hm2 : 2 ≤ m) (hmM : m ≤ M) {P : ℝ≥0}
    (hP : ∀ k, 1 ≤ k → k < m →
      snorm (leftSet S N) w (ser (fun κ => leftTrunc S N (fastFiber S k) κ x)) ≤ P) :
    snorm (leftSet S N) w (ser (fun κ => leftTrunc S N (fastFiber S m) κ x)) ≤
      ((128 * roomGraphTarget (mixedRoomData S) * δ⁻¹.toNNReal *
        (1 + 4 * (2 / S.stateRadius).toNNReal * (1 + m * P)) ^ m : ℝ≥0) : ℝ≥0∞) := by
  have hxb := mixedFastChartDomain_subset_base S N M _ hx
  have hL := (chargeSets_isLowerSet S h N).1
  obtain ⟨hf1, hfinv⟩ := snorm_chartFiberOne_le h R hN hxb hq hqQ
  have hcomp := snorm_fiberComposition_le h R hxb hq hqQ m hP
  set Λ : ℝ≥0 := 1 + 4 * (2 / S.stateRadius).toNNReal * (1 + m * P)
  set εg := roomGraphTarget (mixedRoomData S)
  set rec := ser (mixedCoefficientAnalytic (fun z => z⁻¹)
    (fun κ => leftTrunc S N (fastFiber S 1) κ x))
  set comp := ser (fun ν => mixedFiberComposition S (mixedChartField S x.2.2)
    (fun κ => leftTrunc S N (fastGraph S) κ x)
    (fun l κ => if l < m then leftTrunc S N (fastFiber S l) κ x else 0) m ν)
  have hfac : snorm (leftSet S N) w (ser (fun κ => leftTrunc S N (fastFiber S m) κ x)) =
      snorm (leftSet S N) w (ser (fun κ => leftTrunc S N (fastFiber S 1) κ x) *
        ser (fun κ => leftTrunc S N (fastReducedFiber S m) κ x)) :=
    snorm_congr fun μ hμ => by
      rw [cf_ser, fastFiber_factorization S h hm2 μ x hμ, mixedCoefficientProduct_eq_cf]
  have hred : snorm (leftSet S N) w (ser (fun κ => leftTrunc S N (fastReducedFiber S m) κ x)) ≤
      (δ⁻¹.toNNReal : ℝ≥0∞) * snorm (leftSet S N) w (rec * comp) := by
    apply snorm_le_of_coeff_le
    intro ν hν
    rw [cf_ser, fastReducedFiber_eq_div S h hm2 ν x hν, norm_div, mixedCoefficientProduct_eq_cf,
      div_eq_inv_mul, Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)]
    have hl0 : (1 - (m : ℤ)) ≠ 0 := by omega
    have hlM : (1 - (m : ℤ)).natAbs ≤ M := by omega
    have hm := hmargin ν (1 - (m : ℤ)) hl0 hlM
    have heq : (mixedChartImbalance S ν : ℂ) + (((1 - (m : ℤ)) : ℤ) : ℂ) * (x.1 - x.2.1) =
        (mixedChartImbalance S ν : ℂ) - ((m : ℂ) - 1) * (x.1 - x.2.1) := by
      push_cast; ring
    rw [heq] at hm
    gcongr
  rw [hfac]
  calc _ ≤ snorm (leftSet S N) w (ser (fun κ => leftTrunc S N (fastFiber S 1) κ x)) *
        snorm (leftSet S N) w (ser (fun κ => leftTrunc S N (fastReducedFiber S m) κ x)) :=
        snorm_mul_le hL w _ _
    _ ≤ 2 * ((δ⁻¹.toNNReal : ℝ≥0∞) * (2 * ((32 * εg * Λ ^ m : ℝ≥0) : ℝ≥0∞))) := by
        gcongr
        exact hred.trans (by gcongr; exact (snorm_mul_le hL w _ _).trans (mul_le_mul' hfinv hcomp))
    _ = _ := by push_cast; ring

/-- The exponents of the polynomial fiber bounds. -/
def fiberExponent : ℕ → ℕ
  | 0 => 1
  | m + 1 => 1 + (m + 1) * (fiberExponent m + 1)

theorem fiberExponent_mono : Monotone fiberExponent := by
  refine monotone_nat_of_le_succ fun m => ?_
  show fiberExponent m ≤ 1 + (m + 1) * (fiberExponent m + 1)
  nlinarith

theorem one_le_fiberExponent (m : ℕ) : 1 ≤ fiberExponent m := by
  cases m with
  | zero => exact le_rfl
  | succ m => show 1 ≤ 1 + (m + 1) * (fiberExponent m + 1); omega

/-- The base of the polynomial fiber bounds. -/
def fiberBase (S : MixedSpec) (M : ℕ) : ℝ≥0 :=
  max (max 2 (128 * roomGraphTarget (mixedRoomData S)))
    (1 + 4 * (2 / S.stateRadius).toNNReal * (1 + M))

theorem two_le_fiberBase (S : MixedSpec) (M : ℕ) : 2 ≤ fiberBase S M :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- Polynomial bounds of all fibers up to a given order.
Source: `08-mixed.tex:891–917,1000–1070`. -/
theorem snorm_chartFiber_poly (h : S.damped = true) (R : FastChartRoom S) {N M : ℕ} (hN : 1 ≤ N)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hmargin : mixedChartPoleMargin S M x δ)
    {w q : ℝ≥0} (hq : (q : ℝ) = 2 * w / S.profileRadius) (hqQ : q ≤ roomQ (mixedRoomData S)) :
    ∀ m, 1 ≤ m → m ≤ M →
      snorm (leftSet S N) w (ser (fun κ => leftTrunc S N (fastFiber S m) κ x)) ≤
        (((fiberBase S M * δ⁻¹.toNNReal) ^ fiberExponent m : ℝ≥0) : ℝ≥0∞) := by
  have hxb := mixedFastChartDomain_subset_base S N M _ hx
  set U : ℝ≥0 := fiberBase S M * δ⁻¹.toNNReal with hU
  have hδinv : 1 ≤ δ⁻¹.toNNReal := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)]
    exact one_le_inv₀ hδ |>.mpr hδ1
  have hU2 : 2 ≤ U := by
    calc (2 : ℝ≥0) = 2 * 1 := (mul_one 2).symm
      _ ≤ U := mul_le_mul' (two_le_fiberBase S M) hδinv
  have hU1 : 1 ≤ U := le_trans (by norm_num) hU2
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm1 hmM
    rcases Nat.lt_or_ge m 2 with hm | hm2
    · have hm' : m = 1 := by omega
      subst hm'
      refine (snorm_chartFiberOne_le h R hN hxb hq hqQ).1.trans ?_
      have : (2 : ℝ≥0) ≤ U ^ fiberExponent 1 :=
        hU2.trans (le_self_pow₀ hU1 (by have := one_le_fiberExponent 1; omega))
      exact_mod_cast this
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      set P : ℝ≥0 := U ^ fiberExponent m' with hPdef
      have hP1 : 1 ≤ P := one_le_pow₀ hU1
      have hP : ∀ k, 1 ≤ k → k < m' + 1 →
          snorm (leftSet S N) w (ser (fun κ => leftTrunc S N (fastFiber S k) κ x)) ≤ P := by
        intro k hk1 hk
        refine (ih k hk hk1 (by omega)).trans ?_
        exact_mod_cast pow_le_pow_right₀ hU1 (fiberExponent_mono (by omega : k ≤ m'))
      refine (snorm_chartFiber_step h R hN hx hδ hmargin hq hqQ hm2 hmM hP).trans ?_
      set σ : ℝ≥0 := (2 / S.stateRadius).toNNReal
      have hΛ : 1 + 4 * σ * (1 + ((m' + 1 : ℕ) : ℝ≥0) * P) ≤ U * P := by
        have h1 : 1 + 4 * σ * (1 + ((m' + 1 : ℕ) : ℝ≥0) * P) ≤ (1 + 4 * σ * (1 + M)) * P := by
          rw [← NNReal.coe_le_coe]
          push_cast
          have hσ0 : (0 : ℝ) ≤ σ := σ.2
          have hP1' : (1 : ℝ) ≤ P := by exact_mod_cast hP1
          have hmM' : ((m' : ℝ) + 1) ≤ M := by exact_mod_cast hmM
          nlinarith [mul_le_mul_of_nonneg_left hmM' (mul_nonneg hσ0 (le_trans zero_le_one hP1'))]
        refine h1.trans (mul_le_mul' ?_ le_rfl)
        calc 1 + 4 * σ * (1 + (M : ℝ≥0)) ≤ fiberBase S M := le_max_right _ _
          _ = fiberBase S M * 1 := (mul_one _).symm
          _ ≤ U := mul_le_mul' le_rfl hδinv
      have h128 : 128 * roomGraphTarget (mixedRoomData S) * δ⁻¹.toNNReal ≤ U :=
        mul_le_mul' ((le_max_right _ _).trans (le_max_left _ _)) le_rfl
      have hfin : 128 * roomGraphTarget (mixedRoomData S) * δ⁻¹.toNNReal *
          (1 + 4 * σ * (1 + ((m' + 1 : ℕ) : ℝ≥0) * P)) ^ (m' + 1) ≤
            U ^ fiberExponent (m' + 1) := by
        calc _ ≤ U * (U * P) ^ (m' + 1) := mul_le_mul' h128 (pow_le_pow_left₀ zero_le hΛ _)
          _ = U ^ fiberExponent (m' + 1) := by
              rw [hPdef, ← pow_succ', ← pow_mul, ← pow_succ']
              congr 1
              show _ = 1 + (m' + 1) * (fiberExponent m' + 1)
              ring
      exact_mod_cast hfin

end Hilbert16.MixedLayers
