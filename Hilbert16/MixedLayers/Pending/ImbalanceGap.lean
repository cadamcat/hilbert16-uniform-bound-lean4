import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastRoomGap
/-!
# Nonzero imbalances are at least the lattice gap
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem exists_int_mul_weighted_sum {n : ℕ} (q : Fin n → ℚ)
    (m : Fin n → ℕ) (P : ℕ) (hden : ∀ j, (q j).den ∣ P) :
    ∃ z : ℤ, (z : ℚ) = (P : ℚ) * ∑ j, q j * (m j : ℚ) := by
  classical
  choose k hk using hden
  refine ⟨∑ j, (q j).num * k j * (m j : ℤ), ?_⟩
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hkq : ((q j).den : ℚ) * (k j : ℚ) = (P : ℚ) := by
    exact_mod_cast (hk j).symm
  calc
    (((q j).num * (k j : ℤ) * (m j : ℤ) : ℤ) : ℚ) =
        (q j * (q j).den) * (k j : ℚ) * (m j : ℚ) := by
          push_cast
          rw [Rat.mul_den_eq_num]
    _ = (P : ℚ) * (q j * (m j : ℚ)) := by
          rw [← hkq]
          ring

/- Proof sketch. Let `P = ∏ (left dens) * ∏ (right dens)` (as in `imbalanceGap`, the fields of `mixedRoomData S` reduce by `rfl`). Each `(intercept j) * den_j` is an integer (`Rat.mul_den_eq_num`), and `P / den_j` is a natural number (`Finset.prod_erase_mul` / `Finset.dvd_prod_of_mem`), so `P * imbalance μ` is an integer `z` (expand `mixedChartImbalance`, `mixedRightCost`, `mixedLeftCost` with `slope = false`; push the casts). If the imbalance is nonzero then `z ≠ 0`, so `1 ≤ |z| = P * |imbalance|` (`Int.one_le_abs`), i.e. `1 / P ≤ |imbalance|`. -/
/-- A nonzero imbalance is at least the lattice gap of the room data. -/
theorem imbalanceGap_le (S : MixedSpec) {μ : MixedFastIndex S}
    (hμ : mixedChartImbalance S μ ≠ 0) :
    imbalanceGap (mixedRoomData S) ≤ |(mixedChartImbalance S μ : ℝ)| := by
  let P : ℕ := (∏ j, (S.left.intercept j).den) * ∏ j, (S.right.intercept j).den
  have hleftDen (j : Fin S.left.count) : (S.left.intercept j).den ∣ P := by
    dsimp [P]
    exact Dvd.dvd.mul_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  have hrightDen (j : Fin S.right.count) : (S.right.intercept j).den ∣ P := by
    dsimp [P]
    exact Dvd.dvd.mul_left
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  obtain ⟨zL, hzL⟩ := exists_int_mul_weighted_sum
    (fun j : Fin S.left.count => S.left.intercept j)
    (fun j => μ (Fin.castAdd S.right.count j)) P hleftDen
  obtain ⟨zR, hzR⟩ := exists_int_mul_weighted_sum
    (fun j : Fin S.right.count => S.right.intercept j)
    (fun j => μ (Fin.natAdd S.left.count j)) P hrightDen
  have hL : (zL : ℚ) = (P : ℚ) * mixedLeftCost S false μ := by
    simpa [mixedLeftCost] using hzL
  have hR : (zR : ℚ) = (P : ℚ) * mixedRightCost S false μ := by
    simpa [mixedRightCost] using hzR
  let z : ℤ := zR - zL
  have hz : (z : ℚ) = (P : ℚ) * mixedChartImbalance S μ := by
    dsimp [z]
    rw [Int.cast_sub, hR, hL]
    simp only [mixedChartImbalance, mixedChartRightCharge, mixedChartLeftCharge]
    ring
  have hP : 0 < P := by
    dsimp [P]
    exact Nat.mul_pos
      (Finset.prod_pos fun j _ => (S.left.intercept j).den_pos)
      (Finset.prod_pos fun j _ => (S.right.intercept j).den_pos)
  have hz0 : z ≠ 0 := by
    intro hz0
    apply hμ
    have hzero : (P : ℚ) * mixedChartImbalance S μ = 0 := by
      rw [← hz, hz0]
      simp
    exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hP.ne')
  have hzone : (1 : ℝ) ≤ |(z : ℝ)| := by
    have hzone' : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
    exact_mod_cast hzone'
  have hzreal : (z : ℝ) = (P : ℝ) * (mixedChartImbalance S μ : ℝ) := by
    exact_mod_cast hz
  have hPreal : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  rw [hzreal, abs_mul, abs_of_pos hPreal] at hzone
  have hbound : 1 / (P : ℝ) ≤ |(mixedChartImbalance S μ : ℝ)| :=
    (div_le_iff₀ hPreal).mpr (by simpa [mul_comm] using hzone)
  change 1 / ((∏ j, ((S.left.intercept j).den : ℝ)) *
    ∏ j, ((S.right.intercept j).den : ℝ)) ≤ |(mixedChartImbalance S μ : ℝ)|
  simpa [P] using hbound

end Hilbert16.MixedLayers
