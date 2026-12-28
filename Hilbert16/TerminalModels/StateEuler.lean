import Hilbert16.TerminalModels.AnalyticDiagonal
import Hilbert16.TerminalModels.AnalyticDiagonalRealization
import Hilbert16.TerminalModels.CoordinateEuler
import Hilbert16.TerminalModels.DiagonalWords
import Hilbert16.TerminalModels.MultilinearCoordinates
/-! # Analytic Euler primitives normalized on the whole zero-state slice -/

noncomputable section

namespace Hilbert16.TerminalModels

open scoped BigOperators Topology
open Filter

universe u

variable {𝕜 : Type u} [RCLike 𝕜] {n m : ℕ}

def zeroState (j : Fin n) (x : Fin n → 𝕜) : Fin n → 𝕜 := Function.update x j 0

def stateRates (j : Fin n) : Fin n → ℚ := fun i => if i = j then 1 else 0

theorem state_word_weight_zero (j : Fin n) (k : Fin m → Fin n) :
    diagonalWordWeight (stateRates j) 0 k = 0 ↔ ∀ i, k i ≠ j := by
  classical
  simp only [diagonalWordWeight, zero_add]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by simp [stateRates]; positivity)]
  simp [stateRates]

theorem state_resonance_coefficient
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜) (j : Fin n)
    (x : Fin n → 𝕜) (m : ℕ) :
    analyticDiagonalResonanceSeries p (stateRates j) 0 m (fun _ => x) =
      p m (fun _ => zeroState j x) := by
  classical
  conv_rhs => rw [← coordinateExpansion_one (p m)]
  simp only [analyticDiagonalResonanceSeries, coordinateSeries, coordinateExpansion_apply]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : ∀ i, k i ≠ j
  · simp [diagonalResonanceMultiplier, (state_word_weight_zero j k).mpr h,
      zeroState, Function.update_of_ne, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have heq : k i = j := by simpa using hi
    have hprod : (∏ l : Fin m, zeroState j x (k l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zeroState, heq])
    simp [diagonalResonanceMultiplier, (state_word_weight_zero j k).not.mpr h, hprod]

theorem state_primitive_zero_slice_coefficient
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜) (j : Fin n)
    (x : Fin n → 𝕜) (m : ℕ) :
    analyticDiagonalPrimitiveSeries p (stateRates j) 0 m (fun _ => zeroState j x) = 0 := by
  classical
  simp only [analyticDiagonalPrimitiveSeries, coordinateSeries, coordinateExpansion_apply]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases h : ∀ i, k i ≠ j
  · simp [diagonalPrimitiveMultiplier, (state_word_weight_zero j k).mpr h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have heq : k i = j := by simpa using hi
    have hprod : (∏ l : Fin m, zeroState j x (k l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zeroState, heq])
    simp [hprod]

theorem state_primitive_zero_slice
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜) (j : Fin n) (x : Fin n → 𝕜) :
    (analyticDiagonalPrimitiveSeries p (stateRates j) 0).sum (zeroState j x) = 0 := by
  simp [FormalMultilinearSeries.sum, state_primitive_zero_slice_coefficient]

theorem state_resonance_sum
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜) (j : Fin n) (x : Fin n → 𝕜) :
    (analyticDiagonalResonanceSeries p (stateRates j) 0).sum x = p.sum (zeroState j x) := by
  simp only [FormalMultilinearSeries.sum, state_resonance_coefficient]

theorem continuous_zeroState (j : Fin n) : Continuous (zeroState (𝕜 := 𝕜) j) := by
  classical
  apply continuous_pi
  intro i
  by_cases hi : i = j
  · subst i; simpa [zeroState] using (continuous_const : Continuous (fun _ : Fin n → 𝕜 => (0 : 𝕜)))
  · simpa [zeroState, hi] using (continuous_apply i : Continuous (fun x : Fin n → 𝕜 => x i))

/-- An analytic field vanishing on the zero-state slice has a joint analytic
Euler primitive which vanishes on that entire slice. All remaining arguments
are independent ordinary parameters.
Source: 10-terminal.tex:97–122. -/
theorem analytic_state_euler_primitive (f : (Fin n → 𝕜) → 𝕜)
    (j : Fin n) (hf : AnalyticAt 𝕜 f 0)
    (hzero : ∀ᶠ x in 𝓝 0, f (zeroState j x) = 0) :
    ∃ H : (Fin n → 𝕜) → 𝕜, AnalyticAt 𝕜 H 0 ∧
      (∀ x, H (zeroState j x) = 0) ∧
      ∀ᶠ x in 𝓝 0, f x = x j * fderiv 𝕜 H x (Pi.single j 1) := by
  obtain ⟨p, hp⟩ := hf
  let H := (analyticDiagonalPrimitiveSeries p (stateRates j) 0).sum
  let R := (analyticDiagonalResonanceSeries p (stateRates j) 0).sum
  obtain ⟨hH, hR, hid, hconstant⟩ := analytic_diagonal_realizes_series f p hp (stateRates j) 0
  refine ⟨H, hH, fun x => state_primitive_zero_slice p j x, ?_⟩
  have ht : Tendsto (zeroState (𝕜 := 𝕜) j) (𝓝 0) (𝓝 0) := by
    simpa [zeroState] using (continuous_zeroState (𝕜 := 𝕜) j).continuousAt.tendsto (x := 0)
  filter_upwards [hid, ht.eventually hp.eventually_hasSum, hzero] with x hx hsum hz
  simp only [zero_add] at hsum
  have hRx : R x = 0 := by
    rw [show R x = p.sum (zeroState j x) from state_resonance_sum p j x,
      FormalMultilinearSeries.sum, hsum.tsum_eq, hz]
  have hdir : eulerDirection (fun i => (stateRates j i : 𝕜)) x = x j • Pi.single j 1 := by
    classical
    ext i
    by_cases hi : i = j
    · subst i; simp [eulerDirection, stateRates]
    · simp [eulerDirection, stateRates, hi]
  have heq : f x = x j * fderiv 𝕜 H x (Pi.single j 1) + R x := by
    simpa only [Rat.cast_zero, zero_mul, zero_add, hdir, map_smul, smul_eq_mul] using hx.1
  simpa only [hRx, add_zero] using heq

#print axioms analytic_state_euler_primitive

end Hilbert16.TerminalModels
