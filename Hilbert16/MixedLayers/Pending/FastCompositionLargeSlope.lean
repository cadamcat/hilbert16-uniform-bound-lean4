import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastJointNorm
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastMeroConstant
import Hilbert16.MixedLayers.FastMeroFibers
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.FastFiberOneLargeSlope
import Hilbert16.MixedLayers.Pending.FiberCompositionSeries
import Hilbert16.MixedLayers.Pending.FieldRowNorm
import Hilbert16.MixedLayers.Pending.KnormFiberSer
import Hilbert16.MixedLayers.Pending.KnormLiftF
import Hilbert16.MixedLayers.Pending.KnormVcomp
/-!
# The fiber substitution coefficients at a large slope
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

/- Proof sketch. As `snorm_fiberComposition_le` (FastMeroFibers.lean:46), with the lower set `T := degLE Set.univ D`
(`isLowerSet_degLE`) in place of `leftSet S N`, no truncation, and the large-slope graph bound
`fastGraph_snorm_le_of_large_slope_local` (Pending/FastFiberOneLargeSlope.lean:129; the graph does not read the scalar
slot, `fastGraphCoeff S c η`, so it holds at `(c, z', η)`) in place of the room bounds `mero_base`/`room_constants`. Take
`L := max 1 (64 · B · 2^n / stateRadius)` (`B := S.field.bound`, `n := S.left.count + S.right.count`): then
`snorm T w graph ≤ (2/‖c‖) · 2 B 2^n ≤ stateRadius / 16` for every order. Given `m, P`, the fiber weight
`ρ := (1 + 4σ (1 + m P))⁻¹` with `σ := 2 / stateRadius` keeps `graph + ∑_{l<m} ρ^l t_l` inside the field's Cauchy
polydisc (`snorm_fieldSer_le`, `snorm_vcomp_le_strict`), so the order-`m` coefficient has `snorm ≤ 32 · B · ρ^{-m}`:
`Q := 32 · B₊ · (1 + 4σ (1 + m P))^m`. `L` is chosen before `m`. -/
/-- At a large complex slope the order-`m` substitution coefficient of the field along the output graph has a weighted
bound on the fast indices of bounded degree, given bounds of the lower fibers; the slope threshold does not depend on
the order. Source: `08-mixed.tex:891–917,1094–1118`. -/
theorem snorm_fiberComposition_le_of_large_slope (S : MixedSpec) (h : S.damped = true) (w : ℝ≥0)
    (hw : 4 * (w : ℝ) ≤ S.profileRadius) :
    ∃ L : ℝ, ∀ (m : ℕ) (P : ℝ≥0), ∃ Q : ℝ≥0, ∀ η : ComplexSpace S.ordinaryDimension,
      ‖η - complexify S.parameterCenter‖ < S.parameterRadius →
      ∀ (c z' : ℂ) (D : ℕ), 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖ → L ≤ ‖c‖ →
        (∀ k, 1 ≤ k → k < m →
          snorm (degLE Set.univ D) w (ser fun κ => fastFiber S k κ (c, z', η)) ≤ P) →
        snorm (degLE Set.univ D) w (ser fun ν => mixedFiberComposition S (mixedChartField S η)
          (fun κ => fastGraph S κ (c, z', η))
          (fun l κ => if l < m then fastFiber S l κ (c, z', η) else 0) m ν) ≤ Q := by
  refine ⟨max 1 (64 * S.field.bound * 2 ^ (S.left.count + S.right.count) / S.stateRadius),
    fun m P => ⟨2 * S.field.bound.toNNReal * 2 ^ (S.left.count + S.right.count) *
      (1 + 4 * (2 / S.stateRadius).toNNReal * (1 + m * P)) ^ m,
      fun η hη c z' D hD hL hPf => ?_⟩⟩
  have hsr : 0 < S.stateRadius := S.stateRadius_positive
  have hsr' : S.stateRadius ≠ 0 := hsr.ne'
  have hpr : 0 < S.profileRadius := S.profileRadius_positive
  have hc1 : 1 ≤ ‖c‖ := le_trans (le_max_left _ _) hL
  have hc0 : 0 < ‖c‖ := lt_of_lt_of_le one_pos hc1
  have hc0' : ‖c‖ ≠ 0 := hc0.ne'
  have hbig : 64 * S.field.bound * 2 ^ (S.left.count + S.right.count) / S.stateRadius ≤ ‖c‖ :=
    le_trans (le_max_right _ _) hL
  have hUniv : IsLowerSet (Set.univ : Set (MixedFastIndex S)) := by
    intro μ ν _ _
    trivial
  have hT : IsLowerSet (degLE Set.univ D) := isLowerSet_degLE hUniv D
  -- the output graph bound; the graph does not read the scalar slot
  have hgraph := fastGraph_snorm_le_of_large_slope_local S h hη hw hD hbig
  obtain ⟨g, hg_def⟩ : ∃ g : ℝ≥0, g = (2 / ‖c‖).toNNReal * 2 * S.field.bound.toNNReal *
      2 ^ (S.left.count + S.right.count) := ⟨_, rfl⟩
  have hcast : (g : ℝ≥0∞) = ((2 / ‖c‖).toNNReal : ℝ≥0∞) * 2 * (S.field.bound.toNNReal : ℝ≥0∞) *
      (2 ^ (S.left.count + S.right.count) : ℝ≥0∞) := by
    rw [hg_def]
    push_cast
    rfl
  have hg : snorm (degLE Set.univ D) w (ser fun κ => fastGraph S κ (c, z', η)) ≤ (g : ℝ≥0∞) := by
    rw [hcast]
    exact hgraph
  have hg_real : (g : ℝ) = 2 / ‖c‖ * 2 * (S.field.bound.toNNReal : ℝ) *
      2 ^ (S.left.count + S.right.count) := by
    rw [hg_def]
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [Real.coe_toNNReal _ (div_nonneg zero_le_two (norm_nonneg c))]
  have hb : 64 * (S.field.bound.toNNReal : ℝ) * 2 ^ (S.left.count + S.right.count) ≤
      S.stateRadius * ‖c‖ := by
    rcases le_total 0 S.field.bound with hB | hB
    · rw [Real.coe_toNNReal _ hB]
      have := (div_le_iff₀ hsr).mp hbig
      linarith
    · rw [Real.toNNReal_of_nonpos hB]
      simp only [NNReal.coe_zero, mul_zero, zero_mul]
      exact mul_nonneg hsr.le hc0.le
  set σ : ℝ≥0 := (2 / S.stateRadius).toNNReal with hσ
  have hσ_real : (σ : ℝ) = 2 / S.stateRadius := by
    rw [hσ]
    exact Real.coe_toNNReal _ (div_nonneg zero_le_two hsr.le)
  have hσg : σ * g ≤ 1 / 4 := by
    have h14 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, hσ_real, hg_real, h14]
    have e : 2 / S.stateRadius * (2 / ‖c‖ * 2 * (S.field.bound.toNNReal : ℝ) *
        2 ^ (S.left.count + S.right.count)) =
        8 * (S.field.bound.toNNReal : ℝ) * 2 ^ (S.left.count + S.right.count) /
          (S.stateRadius * ‖c‖) := by
      field_simp
      ring
    rw [e, div_le_iff₀ (mul_pos hsr hc0)]
    nlinarith [hb, mul_nonneg hsr.le hc0.le]
  set Λ : ℝ≥0 := 1 + 4 * σ * (1 + m * P) with hΛ
  have hΛ1 : 1 ≤ Λ := le_add_of_nonneg_right zero_le
  have hΛ0 : Λ ≠ 0 := (lt_of_lt_of_le one_pos hΛ1).ne'
  set ρ : ℝ≥0 := Λ⁻¹ with hρ
  have hρ1 : ρ ≤ 1 := inv_le_one_of_one_le₀ hΛ1
  have hρΛ : ρ * Λ = 1 := inv_mul_cancel₀ hΛ0
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ≥0, q = (2 * (w : ℝ) / S.profileRadius).toNNReal := ⟨_, rfl⟩
  have hq : (q : ℝ) = 2 * (w : ℝ) / S.profileRadius := by
    rw [hq_def]
    exact Real.coe_toNNReal _ (div_nonneg (by positivity) hpr.le)
  have hqleR : 2 * (w : ℝ) / S.profileRadius ≤ 1 / 2 := by
    rw [div_le_iff₀ hpr]
    linarith
  have hqle : q ≤ (1 / 2 : ℝ≥0) := by
    apply NNReal.coe_le_coe.mp
    rw [hq]
    exact hqleR
  have hq1 : q < 1 := lt_of_le_of_lt hqle (by norm_num)
  have hqEle : (q : ℝ≥0∞) ≤ (1 / 2 : ℝ≥0∞) := by
    simpa using (ENNReal.coe_le_coe.mpr hqle)
  have hinv : (1 - (q : ℝ≥0∞))⁻¹ ≤ 2 := inv_one_sub_le_two hqEle
  set φL : MixedFastIndex S → ℂ := fun κ => fastGraph S κ (c, z', η) with hφL
  set tM : ℕ → MixedFastIndex S → ℂ :=
    fun l κ => if l < m then fastFiber S l κ (c, z', η) else 0 with htM
  have hφ0 : φL 0 = 0 := fastGraph_zero (S := S) (c, z', η)
  set G := taylorSeries (mixedChartField S η) with hG
  set V := vcomp (liftS G) (fiberSer φL tM) with hV
  have hser : ser (fun ν => mixedFiberComposition S (mixedChartField S η) φL tM m ν) =
      slice m V :=
    ser_ext fun ν => by rw [cf_ser, mixedFiberComposition_eq_cf S _ hφ0 tM m ν, cf_slice]
  rw [hser]
  set X : ℝ≥0 := g + m * P * ρ with hX
  have hΦ : knorm (degLE Set.univ D) w ρ (fiberSer φL tM) ≤ (X : ℝ≥0∞) := by
    rw [knorm_fiberSer]
    have h2 : ∑' k : ℕ, snorm (degLE Set.univ D) w (ser (tM (k + 1))) * (ρ : ℝ≥0∞) ^ (k + 1) ≤
        (m : ℝ≥0∞) * P * ρ := by
      calc _ ≤ ∑' k : ℕ, (if k + 1 < m then (P : ℝ≥0∞) * ρ else 0) := by
            refine ENNReal.tsum_le_tsum fun k => ?_
            by_cases hk : k + 1 < m
            · rw [if_pos hk]
              have ht : tM (k + 1) = fun κ => fastFiber S (k + 1) κ (c, z', η) := by
                funext κ
                simp [htM, hk]
              rw [ht]
              gcongr
              · exact hPf (k + 1) (by omega) hk
              · calc (ρ : ℝ≥0∞) ^ (k + 1) ≤ (ρ : ℝ≥0∞) ^ 1 :=
                      pow_le_pow_of_le_one zero_le (by exact_mod_cast hρ1) (by omega)
                  _ = ρ := pow_one _
            · rw [if_neg hk]
              have ht : tM (k + 1) = fun _ => 0 := by
                funext κ
                simp [htM, hk]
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
    calc _ ≤ (g : ℝ≥0∞) + (m : ℝ≥0∞) * P * ρ := add_le_add hg h2
      _ = (X : ℝ≥0∞) := by
            rw [hX]
            push_cast
            rfl
  have hσX : σ * X ≤ 1 / 2 := by
    have h2' : σ * (m * P * ρ) ≤ 1 / 4 := by
      rw [← NNReal.coe_le_coe]
      have hΛr : (Λ : ℝ) = 1 + 4 * σ * (1 + m * P) := by
        rw [hΛ]
        push_cast
        ring
      have hΛpos : (0 : ℝ) < Λ := by exact_mod_cast pos_of_ne_zero hΛ0
      have hρr : (ρ : ℝ) = (Λ : ℝ)⁻¹ := by rw [hρ, NNReal.coe_inv]
      push_cast
      rw [hρr, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ hΛpos, hΛr]
      have hσ0 : (0 : ℝ) ≤ σ := σ.2
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hP0 : (0 : ℝ) ≤ P := P.2
      nlinarith [mul_nonneg hσ0 (mul_nonneg hm0 hP0)]
    calc σ * X = σ * g + σ * (m * P * ρ) := by rw [hX, mul_add]
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hσg h2'
      _ = 1 / 2 := by norm_num
  have hknorm : knorm (degLE Set.univ D) w ρ V ≤
      2 * (S.field.bound.toNNReal : ℝ≥0∞) * 2 ^ (S.left.count + S.right.count) := by
    refine (knorm_vcomp_le hT w ρ (liftS G) (fiberSer φL tM)).trans ?_
    set B : ℝ≥0∞ := (S.field.bound.toNNReal : ℝ≥0∞) with hB'
    set δA : ℝ≥0∞ := ((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1 with hδA'
    have hδle : δA ≤ 2 ^ (S.left.count + S.right.count) :=
      tsub_le_self.trans (pow_le_pow_left₀ zero_le hinv _)
    calc _ ≤ ∑' j : ℕ, B * δA * ((σ * X : ℝ≥0) : ℝ≥0∞) ^ j := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          rw [coeff_liftS, knorm_liftF, hG, coeff_taylorSeries_mixedChartField h hη j]
          calc _ ≤ B * (σ : ℝ≥0∞) ^ j * δA * (X : ℝ≥0∞) ^ j :=
                mul_le_mul' (snorm_fieldSer_le S h hη _ w q hq hq1 j)
                  (pow_le_pow_left₀ zero_le hΦ j)
            _ = _ := by push_cast; rw [mul_pow]; ring
      _ = B * δA * (1 - ((σ * X : ℝ≥0) : ℝ≥0∞))⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ ≤ B * δA * 2 := by
          gcongr
          refine inv_one_sub_le_two ?_
          rw [show (1 : ℝ≥0∞) / 2 = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by simp]
          exact_mod_cast hσX
      _ ≤ B * 2 ^ (S.left.count + S.right.count) * 2 := by gcongr
      _ = 2 * B * 2 ^ (S.left.count + S.right.count) := by ring
  have hslice := (snorm_slice_le (degLE Set.univ D) w ρ V m).trans hknorm
  calc snorm (degLE Set.univ D) w (slice m V) =
        snorm (degLE Set.univ D) w (slice m V) * (ρ : ℝ≥0∞) ^ m * (Λ : ℝ≥0∞) ^ m := by
        rw [mul_assoc, ← mul_pow, ← ENNReal.coe_mul, hρΛ, ENNReal.coe_one, one_pow, mul_one]
    _ ≤ 2 * (S.field.bound.toNNReal : ℝ≥0∞) * 2 ^ (S.left.count + S.right.count) *
          (Λ : ℝ≥0∞) ^ m := by
          gcongr
    _ = ((2 * S.field.bound.toNNReal * 2 ^ (S.left.count + S.right.count) * Λ ^ m : ℝ≥0) :
          ℝ≥0∞) := by
        push_cast
        ring

end Hilbert16.MixedLayers
