import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableRealField
/-! # Finite analytic margins on the full independent stable input domain -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Filter
open scoped Topology

theorem positive_square_margin_iff (r x : ℝ) (hr : 0 < r) :
    0 < r ^ 2 - x ^ 2 ↔ |x| < r := by
  constructor
  · intro h
    apply (sq_lt_sq₀ (abs_nonneg x) hr.le).mp
    simpa only [sq_abs] using sub_pos.mp h
  · intro h
    have hs := (sq_lt_sq₀ (abs_nonneg x) hr.le).mpr h
    rw [sq_abs] at hs
    linarith only [hs]

def stableMargins (S : StableSpec) (x : Space (S.ordinaryDimension + 1 + 1)) :
    Space (2 + S.ordinaryDimension) :=
  Fin.append ![Fin.init x 0 - stableThreshold S,
    (S.stateRadius / 4) ^ 2 - (x (Fin.last (S.ordinaryDimension + 1))) ^ 2]
    (fun j => (S.parameterRadius / 2) ^ 2 - (Fin.tail (Fin.init x) j - S.parameterCenter j) ^ 2)

theorem analyticOnNhd_stableMargin (S : StableSpec) (j : Fin (2 + S.ordinaryDimension)) :
    AnalyticOnNhd ℝ (fun x => stableMargins S x j) (stableInputDomain S) := by
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · fin_cases i
    · simp only [stableMargins, Fin.append_left, Matrix.cons_val_zero]
      exact ((ContinuousLinearMap.proj (0 : Fin (S.ordinaryDimension + 1)).castSucc :
        Space (S.ordinaryDimension + 1 + 1) →L[ℝ] ℝ).analyticOnNhd _).sub analyticOnNhd_const
    · simp only [stableMargins, Fin.append_left, Matrix.cons_val_one]
      exact analyticOnNhd_const.sub
        (((ContinuousLinearMap.proj (Fin.last (S.ordinaryDimension + 1)) :
          Space (S.ordinaryDimension + 1 + 1) →L[ℝ] ℝ).analyticOnNhd _).pow 2)
  · simp only [stableMargins, Fin.append_right]
    exact analyticOnNhd_const.sub
      ((((ContinuousLinearMap.proj k.succ.castSucc :
        Space (S.ordinaryDimension + 1 + 1) →L[ℝ] ℝ).analyticOnNhd _).sub
          analyticOnNhd_const).pow 2)

theorem stableInputDomain_iff_margins (S : StableSpec)
    (x : Space (S.ordinaryDimension + 1 + 1)) :
    x ∈ stableInputDomain S ↔ ∀ j, 0 < stableMargins S x j := by
  change (stableThreshold S < Fin.init x 0 ∧
    |x (Fin.last (S.ordinaryDimension + 1))| < S.stateRadius / 4 ∧
    ‖Fin.tail (Fin.init x) - S.parameterCenter‖ < S.parameterRadius / 2) ↔ _
  have hR : 0 < S.stateRadius / 4 := div_pos S.stateRadius_positive (by norm_num)
  have hη : 0 < S.parameterRadius / 2 := half_pos S.parameterRadius_positive
  constructor
  · intro hx j
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · fin_cases i
      · simpa only [stableMargins, Fin.append_left, Matrix.cons_val_zero] using! sub_pos.mpr hx.1
      · simp only [stableMargins, Fin.append_left, Matrix.cons_val_one]
        exact (positive_square_margin_iff _ _ hR).mpr hx.2.1
    · simp only [stableMargins, Fin.append_right]
      apply (positive_square_margin_iff _ _ hη).mpr
      have hcoord := (norm_le_pi_norm (Fin.tail (Fin.init x) - S.parameterCenter) k).trans_lt hx.2.2
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using hcoord
  · intro hx
    have hq := hx ((0 : Fin 2).castAdd S.ordinaryDimension)
    have hv := hx ((1 : Fin 2).castAdd S.ordinaryDimension)
    simp only [stableMargins, Fin.append_left, Matrix.cons_val_zero] at hq
    simp only [stableMargins, Fin.append_left, Matrix.cons_val_one] at hv
    refine ⟨sub_pos.mp hq, (positive_square_margin_iff _ _ hR).mp hv, ?_⟩
    apply (pi_norm_lt_iff hη).mpr
    intro k
    have hk := hx (k.natAdd 2)
    simp only [stableMargins, Fin.append_right] at hk
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (positive_square_margin_iff _ _ hη).mp hk

/-- Every positive-margin limit stays inside the same independent stable
domain, even though the damping coordinate has no upper bound. -/
theorem stable_positive_margin_complete (S : StableSpec)
    (x : ℕ → Space (S.ordinaryDimension + 1 + 1)) (b : Space (S.ordinaryDimension + 1 + 1))
    (hlim : Tendsto x atTop (𝓝 b))
    (hmargin : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ stableMargins S (x k) j) :
    b ∈ stableInputDomain S := by
  apply (stableInputDomain_iff_margins S b).mpr
  intro j
  obtain ⟨c, hc, hbound⟩ := hmargin j
  have hcont : Continuous (fun y => stableMargins S y j) := by
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · fin_cases i <;> simp only [stableMargins, Fin.append_left, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> fun_prop
    · simp only [stableMargins, Fin.append_right]
      fun_prop
  exact hc.trans_le (ge_of_tendsto (hcont.continuousAt.tendsto.comp hlim)
    (Eventually.of_forall hbound))

#print axioms analyticOnNhd_stableMargin
#print axioms stableInputDomain_iff_margins
#print axioms stable_positive_margin_complete

end Hilbert16.TerminalModels
