import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Dimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Index
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerDriftProduct
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerImbalance
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.FormalBasics
import Hilbert16.OneRateLayers.FormalSolution
import Hilbert16.OneRateLayers.Pending.LayerCompositionBound
import Hilbert16.OneRateLayers.Pending.LayerFieldTaylorBound
import Hilbert16.OneRateLayers.Pending.LayerMajorantWeights
import Hilbert16.OneRateLayers.Pending.LayerSliceCauchy
/-!
# Inductive Gevrey-1 majorant bound for `LayerFormalSolution`

This module combines the composition bound, the drift product bound, and the
slow-time slice Cauchy bound into a strong induction on the total weight
`w = j + additiveFastDegree μ` over the shrinking domains `layerStepBox R J j k`.
Specializing to `J = j` yields a pointwise bound on the quarter room
`oneRateBox ... (R.timeRadius / 4) (R.stateRadius / 4) (R.parameterRadius / 4)`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter MvPolynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {S : LayerSpec}

/-! ### Constants for the inductive majorant -/

/-- Small amplitude factor `ε` chosen solely from the rectified field geometry. -/
def layerEps (R : LayerRectification S) : ℝ :=
  min (1 / (2 * layerJetGrowth R)) (R.stateRadius / 48)

theorem layerEps_pos (R : LayerRectification S) : 0 < layerEps R := by
  unfold layerEps
  have hg := layerJetGrowth_pos R
  have hs := R.state_positive
  positivity

theorem layerJetGrowth_mul_layerEps_le (R : LayerRectification S) :
    layerJetGrowth R * layerEps R ≤ 1 / 2 := by
  have hg := layerJetGrowth_pos R
  have hle : layerEps R ≤ 1 / (2 * layerJetGrowth R) := min_le_left _ _
  calc layerJetGrowth R * layerEps R
      ≤ layerJetGrowth R * (1 / (2 * layerJetGrowth R)) :=
        mul_le_mul_of_nonneg_left hle hg.le
    _ = 1 / 2 := by
        have : layerJetGrowth R ≠ 0 := hg.ne'
        field_simp

theorem drift_factor_mul_layerEps_sq_le (R : LayerRectification S) :
    (16 * (R.stateRadius)⁻¹) * (layerEps R) ^ 2 ≤ layerEps R / 3 := by
  have hs := R.state_positive
  have hε := (layerEps_pos R).le
  have hle : layerEps R ≤ R.stateRadius / 48 := min_le_right _ _
  have h1 : (16 * (R.stateRadius)⁻¹) * layerEps R ≤ 1 / 3 := by
    calc (16 * (R.stateRadius)⁻¹) * layerEps R
        ≤ (16 * (R.stateRadius)⁻¹) * (R.stateRadius / 48) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / 3 := by
          have : R.stateRadius ≠ 0 := hs.ne'
          field_simp
          ring
  calc (16 * (R.stateRadius)⁻¹) * (layerEps R) ^ 2
      = ((16 * (R.stateRadius)⁻¹) * layerEps R) * layerEps R := by ring
    _ ≤ (1 / 3) * layerEps R := mul_le_mul_of_nonneg_right h1 hε
    _ = layerEps R / 3 := by ring

/-- Fast-degree geometric growth base `A` chosen after `layerEps R`. -/
def layerBaseA (R : LayerRectification S) : ℝ :=
  max (8 * layerJetGrowth R)
    (24 * R.bound * (32 : ℝ) ^ (layerFastDimension S + 1) * layerJetGrowth R * (layerEps R)⁻¹)

theorem layerBaseA_pos (R : LayerRectification S) : 0 < layerBaseA R := by
  have hg := layerJetGrowth_pos R
  have hle : 8 * layerJetGrowth R ≤ layerBaseA R := le_max_left _ _
  linarith

theorem four_mul_layerJetGrowth_div_layerBaseA_le (R : LayerRectification S) :
    4 * layerJetGrowth R * (layerBaseA R)⁻¹ ≤ 1 / 2 := by
  have hA := layerBaseA_pos R
  have hle : 8 * layerJetGrowth R ≤ layerBaseA R := le_max_left _ _
  rw [ ← div_eq_mul_inv, div_le_iff₀ hA]
  linarith

theorem comp_factor_le_layerEps_div_three (R : LayerRectification S) :
    2 * R.bound * (32 : ℝ) ^ (layerFastDimension S + 1) *
      (4 * layerJetGrowth R * (layerBaseA R)⁻¹) ≤ layerEps R / 3 := by
  have hA := layerBaseA_pos R
  have hε := layerEps_pos R
  have hle : 24 * R.bound * (32 : ℝ) ^ (layerFastDimension S + 1) *
      layerJetGrowth R * (layerEps R)⁻¹ ≤ layerBaseA R := le_max_right _ _
  have hmul : 24 * R.bound * (32 : ℝ) ^ (layerFastDimension S + 1) * layerJetGrowth R ≤
      layerBaseA R * layerEps R := by
    have := mul_le_mul_of_nonneg_right hle hε.le
    rwa [mul_assoc, inv_mul_cancel₀ hε.ne', mul_one] at this
  have hdiv : 8 * R.bound * (32 : ℝ) ^ (layerFastDimension S + 1) * layerJetGrowth R ≤
      (layerEps R / 3) * layerBaseA R := by linarith
  calc 2 * R.bound * (32 : ℝ) ^ (layerFastDimension S + 1) *
        (4 * layerJetGrowth R * (layerBaseA R)⁻¹)
      = (8 * R.bound * (32 : ℝ) ^ (layerFastDimension S + 1) * layerJetGrowth R) *
          (layerBaseA R)⁻¹ := by ring
    _ ≤ ((layerEps R / 3) * layerBaseA R) * (layerBaseA R)⁻¹ :=
        mul_le_mul_of_nonneg_right hdiv (inv_nonneg.mpr hA.le)
    _ = layerEps R / 3 := by
        rw [mul_assoc, mul_inv_cancel₀ hA.ne', mul_one]

/-- Slow-order growth constant `C₁` absorbing the Cauchy strip factor. -/
def layerSlowC (R : LayerRectification S) : ℝ :=
  96 * (R.timeRadius)⁻¹

theorem layerSlowC_pos (R : LayerRectification S) : 0 < layerSlowC R := by
  unfold layerSlowC
  have ht := R.time_positive
  positivity

theorem slow_factor_eq_one_third (R : LayerRectification S) :
    (8 * (R.timeRadius)⁻¹) * (4 * (layerSlowC R)⁻¹) = 1 / 3 := by
  unfold layerSlowC
  have ht : R.timeRadius ≠ 0 := R.time_positive.ne'
  field_simp
  ring

/-! ### Slow-order shift bound for `layerMajorantWeight` -/

theorem laxFinsuppWeight_formalIndex (j : ℕ) (μ : LayerFastIndex S) :
    laxFinsuppWeight (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)) =
      (∏ i : Fin (layerFastDimension S), laxWeight (μ i)) * laxWeight j := by
  unfold laxFinsuppWeight
  rw [Fin.prod_univ_castSucc]
  simp [layerFormalIndex_castSucc, layerFormalIndex_last_FormalSolution]

theorem layerMajorantWeight_pred_le {C₁ A : ℝ} (hC₁ : 0 < C₁) (hA : 0 ≤ A)
    (J : ℕ) {j : ℕ} (hj : 1 ≤ j) (μ : LayerFastIndex S) :
    layerMajorantWeight S C₁ A J (j - 1) μ ≤
      4 * (C₁ * ((J : ℝ) + 1))⁻¹ * layerMajorantWeight S C₁ A J j μ := by
  rw [layerMajorantWeight_eq, layerMajorantWeight_eq,
    laxFinsuppWeight_formalIndex, laxFinsuppWeight_formalIndex]
  have hlax : laxWeight (j - 1) ≤ 4 * laxWeight j := laxWeight_pred_le (Nat.ne_of_gt hj)
  have hCJ_pos : 0 < C₁ * ((J : ℝ) + 1) := by positivity
  have hpow : (C₁ * ((J : ℝ) + 1)) ^ (j - 1) =
      (C₁ * ((J : ℝ) + 1))⁻¹ * (C₁ * ((J : ℝ) + 1)) ^ j := by
    conv_rhs => rw [← Nat.sub_add_cancel hj, pow_succ']
    rw [← mul_assoc, inv_mul_cancel₀ hCJ_pos.ne', one_mul]
  have hprod_nonneg : 0 ≤ ∏ i : Fin (layerFastDimension S), laxWeight (μ i) :=
    Finset.prod_nonneg fun i _ => laxWeight_nonneg (μ i)
  rw [hpow]
  calc (∏ i : Fin (layerFastDimension S), laxWeight (μ i)) * laxWeight (j - 1) *
        (2 : ℝ) ^ ((layerMinSideDegree S μ) ^ 2) *
        ((C₁ * ((J : ℝ) + 1))⁻¹ * (C₁ * ((J : ℝ) + 1)) ^ j) *
        A ^ (additiveFastDegree μ)
      ≤ (∏ i : Fin (layerFastDimension S), laxWeight (μ i)) * (4 * laxWeight j) *
          (2 : ℝ) ^ ((layerMinSideDegree S μ) ^ 2) *
          ((C₁ * ((J : ℝ) + 1))⁻¹ * (C₁ * ((J : ℝ) + 1)) ^ j) *
          A ^ (additiveFastDegree μ) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlax hprod_nonneg)
              (by positivity))
            (by positivity))
          (by positivity)
    _ = 4 * (C₁ * ((J : ℝ) + 1))⁻¹ *
          ((∏ i : Fin (layerFastDimension S), laxWeight (μ i)) * laxWeight j *
            (2 : ℝ) ^ ((layerMinSideDegree S μ) ^ 2) *
            (C₁ * ((J : ℝ) + 1)) ^ j * A ^ (additiveFastDegree μ)) := by
        ring

/-! ### Strong induction on `w = j + additiveFastDegree μ` -/

theorem norm_layerSolution_le_of_layerStepBox (R : LayerRectification S)
    (X : LayerFormalSolution R) (J : ℕ) :
    ∀ w j μ, j + additiveFastDegree μ = w → j ≤ J →
      ∀ x ∈ layerStepBox R J j (layerMinSideDegree S μ),
        ‖X.transform j μ x‖ ≤
          layerEps R * layerMajorantWeight S (layerSlowC R) (layerBaseA R) J j μ ∧
        ‖X.drift j μ x‖ ≤
          layerEps R * layerMajorantWeight S (layerSlowC R) (layerBaseA R) J j μ := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro j μ hw hjJ x hx
    let ε := layerEps R
    let C₁ := layerSlowC R
    let A := layerBaseA R
    let W := layerMajorantWeight S C₁ A J j μ
    have hε_pos : 0 < ε := layerEps_pos R
    have hC₁_pos : 0 < C₁ := layerSlowC_pos R
    have hA_pos : 0 < A := layerBaseA_pos R
    have hW_nonneg : 0 ≤ W :=
      layerFinsuppMajorant_nonneg hC₁_pos.le hA_pos.le J _
    have hx_room : x ∈ layerFormalRoom R :=
      layerStepBox_subset_layerFormalRoom R J j (layerMinSideDegree S μ) hx
    have ht_anal : ∀ j' μ', AnalyticOnNhd ℂ (X.transform j' μ') (layerFormalRoom R) :=
      fun j' μ' => by simpa using X.analytic true j' μ'
    have ht_zero : ∀ j', ∀ y ∈ layerFormalRoom R, X.transform j' 0 y = 0 :=
      fun j' y hy => X.equations.transform_balanced j' 0 y hy layerImbalance_zero
    have hcomp_bound : ‖layerComposition R X.transform j μ x‖ ≤ (ε / 3) * W := by
      have hraw := norm_layerComposition_le_layerMajorantWeight R
        hC₁_pos.le hA_pos hε_pos.le
        (layerJetGrowth_mul_layerEps_le R)
        (four_mul_layerJetGrowth_div_layerBaseA_le R)
        (J := J) (j := j) (μ := μ) hx_room
        (fun j' μ' hj' hdeg' hmin' => by
          have hw' : j' + additiveFastDegree μ' < w := by omega
          have hx' : x ∈ layerStepBox R J j' (layerMinSideDegree S μ') :=
            layerStepBox_mono R hj' hmin' hx
          exact (ih _ hw' j' μ' rfl (hj'.trans hjJ) x hx').1)
      exact hraw.trans (mul_le_mul_of_nonneg_right (comp_factor_le_layerEps_div_three R) hW_nonneg)
    have hdrift_val_bound : ‖X.drift j μ x‖ ≤ ε * W := by
      rw [X.equations.drift_equation j μ x hx_room]
      split_ifs with hb
      · exact hcomp_bound.trans (by nlinarith)
      · rw [norm_zero]
        positivity
    refine ⟨?_, hdrift_val_bound⟩
    by_cases hb : layerImbalance S μ = 0
    · rw [X.equations.transform_balanced j μ x hx_room hb, norm_zero]
      positivity
    · have hdr_prod_bound : ‖layerDriftProduct S X.transform X.drift j μ x‖ ≤ (ε / 3) * W := by
        have hraw := norm_layerDriftProduct_le_layerMajorantWeight R
          hC₁_pos.le hA_pos.le hε_pos.le hx ht_anal ht_zero
          (fun j' μ' hsup => X.equations.drift_support j' μ' x hx_room hsup)
          (fun j' μ' hj' hdeg' y hy => by
            have hw' : j' + additiveFastDegree μ' < w := by omega
            exact (ih _ hw' j' μ' rfl (hj'.trans hjJ) y hy).1)
          (fun j' μ' hj' hdeg' hmin' => by
            have hw' : j' + additiveFastDegree μ' < w := by omega
            have hx' : x ∈ layerStepBox R J j' (layerMinSideDegree S μ') :=
              layerStepBox_mono R hj' hmin' hx
            exact (ih _ hw' j' μ' rfl (hj'.trans hjJ) x hx').2)
        exact hraw.trans (mul_le_mul_of_nonneg_right (drift_factor_mul_layerEps_sq_le R) hW_nonneg)
      have hslow_bound :
          ‖if j = 0 then (0 : ℂ) else deriv (fun s => X.transform (j - 1) μ (s, x.2.1, x.2.2)) x.1‖ ≤
            (ε / 3) * W := by
        split_ifs with hj0
        · rw [norm_zero]
          positivity
        · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
          have hw' : (j - 1) + additiveFastDegree μ < w := by omega
          have hx_pred : x ∈ layerStepBox R J ((j - 1) + 1) (layerMinSideDegree S μ) := by
            simpa [Nat.sub_add_cancel hj1] using hx
          have hcauchy := norm_timeDeriv_le_of_layerStepBox R (ht_anal (j - 1) μ)
            (fun y hy => (ih _ hw' (j - 1) μ rfl (by omega) y hy).1) hx_pred
          have hshift := layerMajorantWeight_pred_le hC₁_pos hA_pos.le J hj1 μ
          have ht_pos := R.time_positive
          have hJ_pos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
          calc ‖deriv (fun s => X.transform (j - 1) μ (s, x.2.1, x.2.2)) x.1‖
              ≤ (8 * (R.timeRadius)⁻¹) * ((J : ℝ) + 1) *
                  (ε * layerMajorantWeight S C₁ A J (j - 1) μ) := hcauchy
            _ ≤ (8 * (R.timeRadius)⁻¹) * ((J : ℝ) + 1) *
                  (ε * (4 * (C₁ * ((J : ℝ) + 1))⁻¹ * W)) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hshift hε_pos.le) (by positivity)
            _ = ((8 * (R.timeRadius)⁻¹) * (4 * C₁⁻¹)) *
                  (((J : ℝ) + 1) * ((J : ℝ) + 1)⁻¹) * ε * W := by
                rw [mul_inv]
                ring
            _ = (ε / 3) * W := by
                rw [mul_inv_cancel₀ hJ_pos.ne', mul_one, slow_factor_eq_one_third R]
                ring
      have heq := X.equations.transform_equation j μ x hx_room hb
      have hΔ : 1 ≤ ‖(layerImbalance S μ : ℂ)‖ := int_cast_norm_ge_one hb
      have hnorm_rhs : ‖(layerImbalance S μ : ℂ) * X.transform j μ x‖ ≤ ε * W := by
        rw [heq]
        calc ‖layerComposition R X.transform j μ x -
                layerDriftProduct S X.transform X.drift j μ x -
                (if j = 0 then 0 else deriv (fun s => X.transform (j - 1) μ (s, x.2.1, x.2.2)) x.1)‖
            ≤ ‖layerComposition R X.transform j μ x -
                layerDriftProduct S X.transform X.drift j μ x‖ +
              ‖if j = 0 then (0 : ℂ) else
                deriv (fun s => X.transform (j - 1) μ (s, x.2.1, x.2.2)) x.1‖ :=
              norm_sub_le _ _
          _ ≤ (‖layerComposition R X.transform j μ x‖ +
                ‖layerDriftProduct S X.transform X.drift j μ x‖) +
              ‖if j = 0 then (0 : ℂ) else
                deriv (fun s => X.transform (j - 1) μ (s, x.2.1, x.2.2)) x.1‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ ((ε / 3) * W + (ε / 3) * W) + (ε / 3) * W :=
              add_le_add (add_le_add hcomp_bound hdr_prod_bound) hslow_bound
          _ = ε * W := by ring
      calc ‖X.transform j μ x‖
          = 1 * ‖X.transform j μ x‖ := (one_mul _).symm
        _ ≤ ‖(layerImbalance S μ : ℂ)‖ * ‖X.transform j μ x‖ :=
            mul_le_mul_of_nonneg_right hΔ (norm_nonneg _)
        _ = ‖(layerImbalance S μ : ℂ) * X.transform j μ x‖ := (norm_mul _ _).symm
        _ ≤ ε * W := hnorm_rhs

/-! ### Quarter-box specialization at `J = j` -/

theorem layerMajorantWeight_le_unweighted {C₁ A : ℝ} (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A)
    (J j : ℕ) (μ : LayerFastIndex S) :
    layerMajorantWeight S C₁ A J j μ ≤
      (2 : ℝ) ^ ((layerMinSideDegree S μ) ^ 2) *
        (C₁ * ((J : ℝ) + 1)) ^ j *
        A ^ (additiveFastDegree μ) := by
  rw [layerMajorantWeight_eq]
  have hlax := laxFinsuppWeight_le_one (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ))
  calc laxFinsuppWeight (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)) *
        (2 : ℝ) ^ ((layerMinSideDegree S μ) ^ 2) *
        (C₁ * ((J : ℝ) + 1)) ^ j * A ^ (additiveFastDegree μ)
      ≤ 1 * (2 : ℝ) ^ ((layerMinSideDegree S μ) ^ 2) *
          (C₁ * ((J : ℝ) + 1)) ^ j * A ^ (additiveFastDegree μ) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hlax (by positivity))
            (by positivity))
          (by positivity)
    _ = (2 : ℝ) ^ ((layerMinSideDegree S μ) ^ 2) *
          (C₁ * ((J : ℝ) + 1)) ^ j * A ^ (additiveFastDegree μ) := by ring

theorem norm_layerSolution_le_of_quarterBox (R : LayerRectification S)
    (X : LayerFormalSolution R) (kind : Bool) (j : ℕ) (μ : LayerFastIndex S)
    {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (R.timeRadius / 4) (R.stateRadius / 4) (R.parameterRadius / 4)) :
    ‖(if kind then X.transform j μ x else X.drift j μ x)‖ ≤
      layerEps R *
        ((2 : ℝ) ^ ((layerMinSideDegree S μ) ^ 2) *
          (layerSlowC R * ((j : ℝ) + 1)) ^ j *
          (layerBaseA R) ^ (additiveFastDegree μ)) := by
  have hx_step : x ∈ layerStepBox R j j (layerMinSideDegree S μ) :=
    quarterBox_subset_layerStepBox R le_rfl (layerMinSideDegree S μ) hx
  have hsol := norm_layerSolution_le_of_layerStepBox R X j (j + additiveFastDegree μ)
    j μ rfl le_rfl x hx_step
  have hε := (layerEps_pos R).le
  have hC₁ := (layerSlowC_pos R).le
  have hA := (layerBaseA_pos R).le
  have hunw := layerMajorantWeight_le_unweighted hC₁ hA j j μ
  cases kind
  · simpa using hsol.2.trans (mul_le_mul_of_nonneg_left hunw hε)
  · simpa using hsol.1.trans (mul_le_mul_of_nonneg_left hunw hε)

/-! ### Fixed-side tail majorant, summability, and Gevrey-1 bound -/

/-- Common positive fast disk radius chosen before any tail request or slow order. -/
def layerFastRadius (R : LayerRectification S) : ℝ :=
  min (R.fastRadius / 16) (1 / (2 * layerBaseA R))

theorem layerFastRadius_pos (R : LayerRectification S) : 0 < layerFastRadius R := by
  unfold layerFastRadius
  have hf := R.fast_positive
  have hA := layerBaseA_pos R
  positivity

theorem layerFastRadius_inside (R : LayerRectification S) :
    8 * layerFastRadius R < R.fastRadius := by
  have hf := R.fast_positive
  have hle : layerFastRadius R ≤ R.fastRadius / 16 := min_le_left _ _
  linarith

theorem layerBaseA_mul_layerFastRadius_le (R : LayerRectification S) :
    layerBaseA R * layerFastRadius R ≤ 1 / 2 := by
  have hA := layerBaseA_pos R
  have hle : layerFastRadius R ≤ 1 / (2 * layerBaseA R) := min_le_right _ _
  calc layerBaseA R * layerFastRadius R
      ≤ layerBaseA R * (1 / (2 * layerBaseA R)) :=
        mul_le_mul_of_nonneg_left hle hA.le
    _ = 1 / 2 := by
        have : layerBaseA R ≠ 0 := hA.ne'
        field_simp

/-- Tail prefactor depending on the fixed side index `r` and slow order `j`,
independent of the opposite fast multi-index `ν`. -/
def layerTailPrefactor (R : LayerRectification S) (r : LayerTailRequest S) (j : ℕ) : ℝ :=
  layerEps R *
    ((2 : ℝ) ^ ((layerRequestFixedDegree r) ^ 2) *
      (layerSlowC R * ((j : ℝ) + 1)) ^ j *
      (layerBaseA R) ^ (layerRequestFixedDegree r))

theorem layerTailPrefactor_nonneg (R : LayerRectification S) (r : LayerTailRequest S) (j : ℕ) :
    0 ≤ layerTailPrefactor R r j := by
  unfold layerTailPrefactor
  have hε := layerEps_pos R
  have hC₁ := layerSlowC_pos R
  have hA := layerBaseA_pos R
  positivity

/-- Majorant for a fixed-side tail request `r`, slow order `j`, and opposite index `ν`. -/
def layerTailMajorant (R : LayerRectification S) (r : LayerTailRequest S) (j : ℕ)
    (ν : Fin r.dimension → ℕ) : ℝ :=
  layerTailPrefactor R r j * (layerBaseA R) ^ (additiveFastDegree ν)

theorem layerTailMajorant_nonneg (R : LayerRectification S) (r : LayerTailRequest S) (j : ℕ)
    (ν : Fin r.dimension → ℕ) : 0 ≤ layerTailMajorant R r j ν := by
  unfold layerTailMajorant
  have hpre := layerTailPrefactor_nonneg R r j
  have hA := layerBaseA_pos R
  positivity

theorem norm_layerSolution_request_le (R : LayerRectification S)
    (X : LayerFormalSolution R) (kind : Bool) (r : LayerTailRequest S) (j : ℕ)
    (ν : Fin r.dimension → ℕ) {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * (R.timeRadius / 16)) (4 * (R.stateRadius / 16)) (4 * (R.parameterRadius / 16))) :
    ‖(if kind then X.transform j (r.index ν) x else X.drift j (r.index ν) x)‖ ≤
      layerTailMajorant R r j ν := by
  have hx_q : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (R.timeRadius / 4) (R.stateRadius / 4) (R.parameterRadius / 4) := by
    have ht : 4 * (R.timeRadius / 16) = R.timeRadius / 4 := by ring
    have hs : 4 * (R.stateRadius / 16) = R.stateRadius / 4 := by ring
    have hp : 4 * (R.parameterRadius / 16) = R.parameterRadius / 4 := by ring
    rwa [ht, hs, hp] at hx
  have hq := norm_layerSolution_le_of_quarterBox R X kind j (r.index ν) hx_q
  have hmin : (2 : ℝ) ^ ((layerMinSideDegree S (r.index ν)) ^ 2) ≤
      (2 : ℝ) ^ ((layerRequestFixedDegree r) ^ 2) := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    have hle := layerMinSideDegree_request_le S r ν
    nlinarith
  have hdeg : (layerBaseA R) ^ (additiveFastDegree (r.index ν)) =
      (layerBaseA R) ^ (layerRequestFixedDegree r) * (layerBaseA R) ^ (additiveFastDegree ν) := by
    rw [additiveFastDegree_request S r ν, pow_add]
  have hε := (layerEps_pos R).le
  have hC₁ := (layerSlowC_pos R).le
  have hA := (layerBaseA_pos R).le
  refine hq.trans ?_
  unfold layerTailMajorant layerTailPrefactor
  rw [hdeg]
  calc layerEps R *
        ((2 : ℝ) ^ ((layerMinSideDegree S (r.index ν)) ^ 2) *
          (layerSlowC R * ((j : ℝ) + 1)) ^ j *
          ((layerBaseA R) ^ (layerRequestFixedDegree r) *
            (layerBaseA R) ^ (additiveFastDegree ν)))
      ≤ layerEps R *
          ((2 : ℝ) ^ ((layerRequestFixedDegree r) ^ 2) *
            (layerSlowC R * ((j : ℝ) + 1)) ^ j *
            ((layerBaseA R) ^ (layerRequestFixedDegree r) *
              (layerBaseA R) ^ (additiveFastDegree ν))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmin (by positivity))
            (by positivity))
          hε
    _ = layerEps R *
          ((2 : ℝ) ^ ((layerRequestFixedDegree r) ^ 2) *
            (layerSlowC R * ((j : ℝ) + 1)) ^ j *
            (layerBaseA R) ^ (layerRequestFixedDegree r)) *
          (layerBaseA R) ^ (additiveFastDegree ν) := by ring

theorem summable_layerTailMajorant (R : LayerRectification S) (r : LayerTailRequest S) (j : ℕ) :
    Summable (fun ν : Fin r.dimension → ℕ =>
      layerTailMajorant R r j ν * (layerFastRadius R) ^ (additiveFastDegree ν)) := by
  have hrew : (fun ν : Fin r.dimension → ℕ =>
      layerTailMajorant R r j ν * (layerFastRadius R) ^ (additiveFastDegree ν)) =
    fun ν : Fin r.dimension → ℕ =>
      layerTailPrefactor R r j *
        (layerBaseA R * layerFastRadius R) ^ (additiveFastDegree ν) := by
    funext ν
    unfold layerTailMajorant
    rw [mul_assoc, ← mul_pow]
  rw [hrew]
  have hA := layerBaseA_pos R
  have hf := layerFastRadius_pos R
  have hprod_lt : layerBaseA R * layerFastRadius R < 1 :=
    (layerBaseA_mul_layerFastRadius_le R).trans_lt (by norm_num)
  exact (summable_fastDegree_geometric r.dimension (by positivity) hprod_lt).mul_left _

/-- Gevrey-1 growth constant for a fixed-side tail request `r`. -/
def layerTailConstant (R : LayerRectification S) (r : LayerTailRequest S) : ℝ :=
  max
    (layerEps R * (2 : ℝ) ^ ((layerRequestFixedDegree r) ^ 2) *
      (layerBaseA R) ^ (layerRequestFixedDegree r) * (2 : ℝ) ^ r.dimension * Real.exp 1)
    (layerSlowC R * Real.exp 1)

theorem layerTailConstant_pos (R : LayerRectification S) (r : LayerTailRequest S) :
    0 < layerTailConstant R r := by
  have hC₁ := layerSlowC_pos R
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  exact (mul_pos hC₁ hexp).trans_le (le_max_right _ _)

theorem tsum_layerTailMajorant_le (R : LayerRectification S) (r : LayerTailRequest S) (j : ℕ) :
    (∑' ν : Fin r.dimension → ℕ,
      layerTailMajorant R r j ν * (layerFastRadius R) ^ (additiveFastDegree ν)) ≤
      (layerTailConstant R r) ^ (j + 1) * (j.factorial : ℝ) := by
  have hrew : (fun ν : Fin r.dimension → ℕ =>
      layerTailMajorant R r j ν * (layerFastRadius R) ^ (additiveFastDegree ν)) =
    fun ν : Fin r.dimension → ℕ =>
      layerTailPrefactor R r j *
        (layerBaseA R * layerFastRadius R) ^ (additiveFastDegree ν) := by
    funext ν
    unfold layerTailMajorant
    rw [mul_assoc, ← mul_pow]
  rw [hrew, tsum_mul_left]
  have hA := layerBaseA_pos R
  have hf := layerFastRadius_pos R
  have hε := layerEps_pos R
  have hC₁ := layerSlowC_pos R
  have hprod_le := layerBaseA_mul_layerFastRadius_le R
  have hprod_lt : layerBaseA R * layerFastRadius R < 1 := hprod_le.trans_lt (by norm_num)
  rw [tsum_fastDegree_geometric r.dimension (by positivity) hprod_lt]
  have hinv_le : (1 - layerBaseA R * layerFastRadius R)⁻¹ ≤ 2 := by
    have hsub : (1 / 2 : ℝ) ≤ 1 - layerBaseA R * layerFastRadius R := by linarith
    calc (1 - layerBaseA R * layerFastRadius R)⁻¹
        ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsub
      _ = 2 := by norm_num
  have hpow_dim : ((1 - layerBaseA R * layerFastRadius R)⁻¹) ^ r.dimension ≤
      (2 : ℝ) ^ r.dimension :=
    pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv_le r.dimension
  have hpre_nonneg := layerTailPrefactor_nonneg R r j
  have hslow_pow : (layerSlowC R * ((j : ℝ) + 1)) ^ j ≤
      Real.exp 1 * (layerSlowC R * Real.exp 1) ^ j * (j.factorial : ℝ) := by
    calc (layerSlowC R * ((j : ℝ) + 1)) ^ j
        = (layerSlowC R) ^ j * ((j : ℝ) + 1) ^ j := mul_pow _ _ _
      _ ≤ (layerSlowC R) ^ j * (Real.exp 1 ^ (j + 1) * (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (succ_pow_le_exp_mul_factorial j) (by positivity)
      _ = Real.exp 1 * (layerSlowC R * Real.exp 1) ^ j * (j.factorial : ℝ) := by
          rw [pow_succ', mul_pow]
          ring
  have hK₀ : layerEps R * (2 : ℝ) ^ ((layerRequestFixedDegree r) ^ 2) *
      (layerBaseA R) ^ (layerRequestFixedDegree r) * (2 : ℝ) ^ r.dimension * Real.exp 1 ≤
      layerTailConstant R r := le_max_left _ _
  have hK₁ : (layerSlowC R * Real.exp 1) ^ j ≤ (layerTailConstant R r) ^ j :=
    pow_le_pow_left₀ (by positivity) (le_max_right _ _) j
  have hK_pos := layerTailConstant_pos R r
  calc layerTailPrefactor R r j *
        ((1 - layerBaseA R * layerFastRadius R)⁻¹) ^ r.dimension
      ≤ layerTailPrefactor R r j * (2 : ℝ) ^ r.dimension :=
        mul_le_mul_of_nonneg_left hpow_dim hpre_nonneg
    _ = (layerEps R * (2 : ℝ) ^ ((layerRequestFixedDegree r) ^ 2) *
          (layerBaseA R) ^ (layerRequestFixedDegree r) * (2 : ℝ) ^ r.dimension) *
          (layerSlowC R * ((j : ℝ) + 1)) ^ j := by
        unfold layerTailPrefactor
        ring
    _ ≤ (layerEps R * (2 : ℝ) ^ ((layerRequestFixedDegree r) ^ 2) *
          (layerBaseA R) ^ (layerRequestFixedDegree r) * (2 : ℝ) ^ r.dimension) *
          (Real.exp 1 * (layerSlowC R * Real.exp 1) ^ j * (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hslow_pow (by positivity)
    _ = (layerEps R * (2 : ℝ) ^ ((layerRequestFixedDegree r) ^ 2) *
          (layerBaseA R) ^ (layerRequestFixedDegree r) * (2 : ℝ) ^ r.dimension * Real.exp 1) *
          (layerSlowC R * Real.exp 1) ^ j * (j.factorial : ℝ) := by ring
    _ ≤ (layerTailConstant R r * (layerTailConstant R r) ^ j) * (j.factorial : ℝ) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul hK₀ hK₁ (by positivity) hK_pos.le) (by positivity)
    _ = (layerTailConstant R r) ^ (j + 1) * (j.factorial : ℝ) := by
        rw [pow_succ']

end Hilbert16.OneRateLayers
