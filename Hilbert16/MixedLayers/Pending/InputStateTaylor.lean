import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
/-!
# State Taylor coefficients of the input logarithm
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. If `¬ mixedChartRightCharge S κ < N` the function is the constant `0`
(unfold `rightTruncState`), so every iterated derivative at `0` is `0`. Otherwise it is
`z ↦ ∑' m, a m * z ^ m` with `a m = fastInputCoeff S x.1 x.2.2 κ m` (unfold `fastInputLog`), and
`R.input_coeff_bound N κ x m hx hB` gives `‖a m‖ * (8 * R.stateRadius) ^ m ≤ K`, so the scalar
series `FormalMultilinearSeries.ofScalars ℂ a` has radius `≥ 8 * R.stateRadius > 0`
(`R.state_positive`) and the function has this power series at `0`
(`HasFPowerSeriesOnBall`, `ofScalars` sum). Then `HasFPowerSeriesOnBall.factorial_smul`
(with `iteratedDeriv_eq_iteratedFDeriv`) gives `iteratedDeriv j f 0 = j ! * a j`. -/
/-- The `j`-th state Taylor coefficient at zero of the truncated input logarithm is the
`j`-th input coefficient below the input cutoff and zero above it. -/
theorem rightTruncState_inputLog_taylor (S : MixedSpec) (R : FastChartRoom S) {N : ℕ}
    (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius))
    (κ : MixedFastIndex S) (j : ℕ) :
    iteratedDeriv j (fun z => rightTruncState S N (fastInputLog S) κ (x, z)) 0 /
        (j.factorial : ℂ) =
      if mixedChartRightCharge S κ < N then fastInputCoeff S x.1 x.2.2 κ j else 0 := by
  classical
  by_cases hB : mixedChartRightCharge S κ < N
  · let a : ℕ → ℂ := fun m => fastInputCoeff S x.1 x.2.2 κ m
    let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
    let r : NNReal := ⟨4 * R.stateRadius,
      mul_nonneg (by norm_num) R.state_positive.le⟩
    have hrval : (r : ℝ) = 4 * R.stateRadius := rfl
    have hcoeff (m : ℕ) :
        ‖a m‖ * (4 * R.stateRadius) ^ m ≤ R.inputMajorant κ * (1 / 2 : ℝ) ^ m := by
      dsimp [a]
      have hb := R.input_coeff_bound N κ x m hx hB
      calc
        _ = (‖fastInputCoeff S x.1 x.2.2 κ m‖ * (8 * R.stateRadius) ^ m) *
              (1 / 2 : ℝ) ^ m := by
          rw [show 4 * R.stateRadius = (1 / 2 : ℝ) * (8 * R.stateRadius) by ring,
            mul_pow]
          ring
        _ ≤ R.inputMajorant κ * (1 / 2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hb (by positivity)
    have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) := by
      apply summable_geometric_of_lt_one
      · norm_num
      · norm_num
    have hmajorant : Summable (fun m : ℕ => R.inputMajorant κ * (1 / 2 : ℝ) ^ m) :=
      hgeom.mul_left _
    have hsum : Summable (fun m : ℕ => ‖p m‖ * (r : ℝ) ^ m) := by
      apply hmajorant.of_nonneg_of_le
      · intro m
        positivity
      · intro m
        change ‖FormalMultilinearSeries.ofScalars ℂ a m‖ * (r : ℝ) ^ m ≤ _
        calc
          _ = ‖a m‖ * (4 * R.stateRadius) ^ m := by
            rw [hrval, FormalMultilinearSeries.ofScalars_norm]
          _ ≤ _ := hcoeff m
    have hrpos : 0 < r := by
      apply NNReal.coe_pos.mp
      rw [hrval]
      exact mul_pos (by norm_num) R.state_positive
    have hrad : 0 < p.radius := by
      have hle : (r : ENNReal) ≤ p.radius :=
        p.le_radius_of_summable_norm (r := r) hsum
      have hr : (0 : ENNReal) < (r : ENNReal) := by exact_mod_cast hrpos
      exact hr.trans_le hle
    have hseries := p.hasFPowerSeriesOnBall hrad
    have hfac := hseries.factorial_smul (1 : ℂ)
    simp only [p, FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, one_pow, one_mul, smul_eq_mul,
      FormalMultilinearSeries.coeff_ofScalars] at hfac
    have h := hfac j
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at h
    have htaylor : iteratedDeriv j
        (FormalMultilinearSeries.ofScalarsSum (E := ℂ) a) 0 =
          (j.factorial : ℂ) * a j := by
      simpa [FormalMultilinearSeries.ofScalarsSum, mul_comm] using h.symm
    have hfun : (fun z => rightTruncState S N (fastInputLog S) κ (x, z)) =
        FormalMultilinearSeries.ofScalarsSum (E := ℂ) a := by
      funext z
      simp [rightTruncState, hB, fastInputLog, a,
        FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul]
    rw [hfun, htaylor]
    simp [a, hB, Nat.cast_ne_zero.mpr j.factorial_ne_zero]
  · have hf : (fun z => rightTruncState S N (fastInputLog S) κ (x, z)) =
        (fun _ : ℂ => (0 : ℂ)) := by
      funext z
      simp [rightTruncState, hB]
    rw [hf]
    by_cases hn : mixedChartRightCharge S κ < N
    · exact (hB hn).elim
    · simp [hn]

end Hilbert16.MixedLayers
