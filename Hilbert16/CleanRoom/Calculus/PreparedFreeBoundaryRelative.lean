import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.CleanRoom.Calculus.PreparedFreeTowerBounds
/-! # The real relative speed at a free-to-dependent boundary -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set

/-- The first dependent row dominates the exponential-polynomial
contribution of the terminal free scale, uniformly in its speed bound.
Source: `02-flags.tex:380–385,449–467`. -/
theorem freeBoundaryTower_base_from_polylog {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (N : ℕ) :
    ∃ floor : ℝ, ∀ u v f s : ℝ, floor ≤ u → 0 ≤ v →
      v ≤ C * u * (1 + Real.log u) ^ N →
      a * Real.exp u ≤ f → a * (Real.exp u * v) ≤ s →
      Real.exp u ^ 2 ≤ Real.exp (f / 4) ∧
      2 * Real.exp u ^ 2 * v ≤ Real.exp (f / 4) ∧ 2 * v ≤ s := by
  obtain ⟨floor₁, growth⟩ := eventually_atTop.mp
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 1)).eventually
      (Iio_mem_nhds (one_div_pos.mpr hC)))
  obtain ⟨floor₂, height⟩ := eventually_atTop.mp
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).eventually
      (Iio_mem_nhds (show 0 < a / 16 by positivity)))
  let floor := max 1 (max floor₁ (max floor₂ (Real.log (2 / a))))
  refine ⟨floor, fun u v f s late vNonneg vBound fBound sBound => ?_⟩
  have uOne : 1 ≤ u := (le_max_left _ _).trans late
  have uPos : 0 < u := zero_lt_one.trans_le uOne
  have logNonneg : 0 ≤ 1 + Real.log u := by linarith [Real.log_nonneg uOne]
  have logBound : 1 + Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos uPos]
  have rate : v ≤ C * u ^ (N + 1) := vBound.trans (by
    rw [pow_succ]
    calc
      _ ≤ C * u * u ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ logNonneg logBound _) (by positivity)
      _ = _ := by ring)
  have growthU := growth u ((le_max_left _ _).trans ((le_max_right _ _).trans late))
  change u ^ (N + 1) * Real.exp (-u) < 1 / C at growthU
  have small := (lt_div_iff₀ hC).mp growthU
  have freeRate : v ≤ Real.exp u := by
    apply rate.trans
    apply (mul_le_mul_iff_right₀ (Real.exp_pos (-u))).mp
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using small.le
  have heightU := height u ((le_max_left _ _).trans
    ((le_max_right floor₁ _).trans ((le_max_right _ _).trans late)))
  change u ^ 1 * Real.exp (-u) < a / 16 at heightU
  rw [pow_one] at heightU
  have heightBound : u ≤ a / 16 * Real.exp u := by
    simpa only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] using
      (mul_le_mul_of_nonneg_right heightU.le (Real.exp_pos u).le)
  have four : 4 * u ≤ f / 4 := by linarith only [heightBound, fBound]
  have eOne : 1 ≤ Real.exp u := Real.one_le_exp uPos.le
  have eTwo : 2 ≤ Real.exp u := by linarith only [Real.add_one_le_exp u, uOne]
  have terminal : 2 ≤ a * Real.exp u := by
    have cut := (le_max_right floor₂ _).trans ((le_max_right floor₁ _).trans
      ((le_max_right 1 _).trans late))
    have large := Real.exp_le_exp.mpr cut
    rw [Real.exp_log (show 0 < 2 / a by positivity)] at large
    exact (div_le_iff₀ ha).mp large |>.trans_eq (mul_comm _ _)
  have power : Real.exp u * Real.exp u * Real.exp u * Real.exp u = Real.exp (4 * u) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1 <;> ring
  have square : Real.exp u ^ 2 ≤ Real.exp (4 * u) := by
    rw [← power]
    nlinarith only [mul_nonneg (sq_nonneg (Real.exp u)) (sub_nonneg.mpr (one_le_pow₀ eOne (n := 2)))]
  have speed : 2 * Real.exp u ^ 2 * v ≤ Real.exp (4 * u) := calc
    _ ≤ 2 * Real.exp u ^ 2 * Real.exp u :=
      mul_le_mul_of_nonneg_left freeRate (by positivity)
    _ ≤ _ := by
      rw [← power]
      have paid := mul_le_mul_of_nonneg_right eTwo (show 0 ≤ Real.exp u ^ 2 * Real.exp u by positivity)
      linarith only [paid]
  exact ⟨square.trans (Real.exp_le_exp.mpr four), speed.trans (Real.exp_le_exp.mpr four),
    (mul_le_mul_of_nonneg_right terminal vNonneg).trans_eq (mul_assoc _ _ _) |>.trans sBound⟩

/-- The logarithmic speed of the free boundary tower is paid by the
dependent leading chain. At a positive tower depth it is the derivative
of the preceding tower, which is dominated by the next dependent speed.
Source: `02-flags.tex:449–467`. -/
theorem freeBoundaryTower_bounds_of_lowerChain {z v : ℝ} (d : ℕ) (f s : ℕ → ℝ)
    (baseValue : z ^ 2 ≤ Real.exp (f 0 / 4))
    (baseDerivative : 2 * z ^ 2 * v ≤ Real.exp (f 0 / 4))
    (firstRate : 2 * v ≤ s 0)
    (rowGrowth : ∀ j < d, 8 * Real.exp (f j / 4) ≤ f (j + 1) ∧
      Real.exp (f j / 4) ≤ s (j + 1)) :
    let Y := (Real.exp^[d]) (z ^ 2)
    let W := freeBoundaryTowerDerivative z v d
    Y ≤ Real.exp (f d / 4) ∧ W ≤ Real.exp (f d / 4) ∧ W ≤ Y * s d := by
  intro Y₀ W₀
  let Y (j : ℕ) := (Real.exp^[j]) (z ^ 2)
  let W := freeBoundaryTowerDerivative z v
  have towerStep (j : ℕ) : Y (j + 1) = Real.exp (Y j) :=
    Function.iterate_succ_apply' _ _ _
  have speedStep (j : ℕ) : W (j + 1) = Real.exp (Y j) * W j := rfl
  have bounds (j : ℕ) (jLe : j ≤ d) :
      Y j ≤ Real.exp (f j / 4) ∧ W j ≤ Real.exp (f j / 4) ∧ W j ≤ Y j * s j := by
    induction j with
    | zero =>
      refine ⟨baseValue, baseDerivative, ?_⟩
      change 2 * z ^ 2 * v ≤ z ^ 2 * s 0
      calc
        _ = z ^ 2 * (2 * v) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left firstRate (sq_nonneg _)
    | succ j ih =>
      obtain ⟨value, speed, _⟩ := ih (Nat.le_of_succ_le jLe)
      obtain ⟨nextValue, nextSpeed⟩ := rowGrowth j (by omega)
      have next : Y j + W j ≤ f (j + 1) / 4 := by
        linarith only [value, speed, nextValue]
      rw [towerStep, speedStep]
      refine ⟨Real.exp_le_exp.mpr ?_, ?_,
        mul_le_mul_of_nonneg_left (speed.trans nextSpeed) (Real.exp_pos _).le⟩
      · linarith only [value, nextValue, (Real.exp_pos (f j / 4)).le]
      · calc
          _ ≤ Real.exp (Y j) * Real.exp (W j) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            linarith only [Real.add_one_le_exp (W j)]
          _ = Real.exp (Y j + W j) := (Real.exp_add _ _).symm
          _ ≤ _ := Real.exp_le_exp.mpr next
  exact bounds d le_rfl

/-- The same tower bounds pay its logarithmic speed.
Source: `02-flags.tex:327–336,461–467`. -/
theorem freeBoundaryTower_logSpeed_le_chain {z v : ℝ} (d : ℕ) (f s : ℕ → ℝ)
    (baseValue : z ^ 2 ≤ Real.exp (f 0 / 4))
    (baseDerivative : 2 * z ^ 2 * v ≤ Real.exp (f 0 / 4))
    (firstRate : 2 * v ≤ s 0)
    (rowGrowth : ∀ j < d, 8 * Real.exp (f j / 4) ≤ f (j + 1) ∧
      Real.exp (f j / 4) ≤ s (j + 1)) :
    freeBoundaryTowerDerivative z v d ≤ (Real.exp^[d]) (z ^ 2) * s d := by
  exact (freeBoundaryTower_bounds_of_lowerChain d f s baseValue baseDerivative firstRate rowGrowth).2.2

/-- Across the boundary, the positive uncapped offset adds equally to
the logarithm and the speed. The relative gap is therefore bounded by
four times the next speed once that speed pays the tower's logarithmic
derivative. Source: `02-flags.tex:327–336,461–467`. -/
theorem freeBoundary_relative_gap_speed {Y W x f s : ℝ} (yOne : 1 ≤ Y)
    (offset : 0 ≤ x) (nextValue : f ≤ Y / 2) (nextSpeed : 1 ≤ s)
    (towerSpeed : W ≤ Y * s) :
    (2 * Y * W + x - s) / (Y ^ 2 + x - f) ≤ 4 * s := by
  have yNonneg := zero_le_one.trans yOne
  have ySquare : Y ≤ Y ^ 2 := by
    nlinarith only [mul_nonneg yNonneg (sub_nonneg.mpr yOne)]
  have lower : Y ^ 2 / 2 + x ≤ Y ^ 2 + x - f := by
    linarith only [nextValue, ySquare]
  have positive : 0 < Y ^ 2 + x - f := by
    linarith only [lower, ySquare, yOne, offset]
  have sNonneg := zero_le_one.trans nextSpeed
  apply (div_le_iff₀ positive).mpr
  calc
    _ ≤ 2 * Y * (Y * s) + x := by
      have speed := mul_le_mul_of_nonneg_left towerSpeed (show 0 ≤ 2 * Y by positivity)
      linarith only [speed, sNonneg]
    _ ≤ (4 * s) * (Y ^ 2 / 2 + x) := by
      nlinarith only [mul_nonneg offset (show 0 ≤ 4 * s - 1 by linarith only [nextSpeed])]
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

#print axioms freeBoundaryTower_bounds_of_lowerChain
#print axioms freeBoundaryTower_base_from_polylog
#print axioms freeBoundaryTower_logSpeed_le_chain
#print axioms freeBoundary_relative_gap_speed

end Hilbert16.CleanRoom
