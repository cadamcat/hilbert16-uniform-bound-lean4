import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
/-!
# The layer charges are whole multiples of the common step
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Write each intercept as `I = p / q` (`Rat.num_div_den`) and put `Q := (∏ left denominators) *
(∏ right denominators)`, so `fastOmega S = 1 / Q`. Then `charge / ω = Q * charge = ∑_j p_j (Q / q_j) μ_j`, and `Q / q_j` is a
natural number (`Finset.dvd_prod_of_mem`), while `p_j ≥ 0` because the intercepts are positive on a damped specification
(`S.damped_rates h`). So `charge / ω` is the cast of a natural number `n`, `⌊charge / ω⌋₊ = n` (`Nat.floor_natCast`), and
`n * ω = charge`. The right charge is the same with `Fin.natAdd` and the right intercepts. Unfold `fastDampingSteps`,
`mixedChartLeftCharge`, `mixedChartRightCharge`, `mixedLeftCost`, `mixedRightCost` (slope flag `false`). -/

/-- A nonnegative rational sum with denominators dividing `Q` becomes a natural number after multiplication by `Q`:
the scaled numerators are natural numbers. -/
private theorem fastCharge_mul_den_natural {n : ℕ} (I : Fin n → ℚ) (k : Fin n → ℕ) (Q : ℕ)
    (hI : ∀ j, 0 ≤ I j) (hd : ∀ j, (I j).den ∣ Q) :
    ∃ m : ℕ, (Q : ℚ) * ∑ j, I j * (k j : ℚ) = m := by
  refine ⟨∑ j, (I j).num.toNat * (Q / (I j).den) * k j, ?_⟩
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, hc⟩ := hd j
  have hden : 0 < (I j).den := (I j).den_pos
  have hQdiv : Q / (I j).den = c := by
    rw [hc, Nat.mul_div_cancel_left c hden]
  have hnum : (((I j).num.toNat : ℕ) : ℚ) = ((I j).num : ℚ) := by
    have h0 : 0 ≤ (I j).num := Rat.num_nonneg.mpr (hI j)
    exact_mod_cast Int.toNat_of_nonneg h0
  have hr : I j * (I j).den = (I j).num := Rat.mul_den_eq_num (I j)
  rw [hQdiv, hc]
  simp only [Nat.cast_mul, hnum]
  linear_combination ((c : ℚ) * (k j : ℚ)) * hr

/-- On a damped specification the left and the right charge of a layer index are whole multiples of the common step `ω`;
the multiples are the damping steps. -/
theorem fastDampingSteps_mul_omega (S : MixedSpec) (h : S.damped = true) (μ : MixedFastIndex S) :
    (fastDampingSteps S false μ : ℚ) * fastOmega S = mixedChartLeftCharge S μ ∧
      (fastDampingSteps S true μ : ℚ) * fastOmega S = mixedChartRightCharge S μ := by
  have hr := S.damped_rates h
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ,
      Q = (∏ j, (S.left.intercept j).den) * ∏ j, (S.right.intercept j).den := ⟨_, rfl⟩
  have hQpos : 0 < Q := by
    rw [hQ]
    exact Nat.mul_pos (Finset.prod_pos fun j _ => (S.left.intercept j).den_pos)
      (Finset.prod_pos fun j _ => (S.right.intercept j).den_pos)
  have hω : fastOmega S = 1 / (Q : ℚ) := by
    rw [hQ]
    simp [fastOmega, Nat.cast_mul, Nat.cast_prod]
  have hωne : fastOmega S ≠ 0 := by
    rw [hω]
    exact one_div_ne_zero (Nat.cast_ne_zero.mpr hQpos.ne')
  have hLq : mixedChartLeftCharge S μ =
      ∑ j, S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ) := by
    simp [mixedChartLeftCharge, mixedLeftCost]
  have hRq : mixedChartRightCharge S μ =
      ∑ j, S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ) := by
    simp [mixedChartRightCharge, mixedRightCost]
  obtain ⟨mL, hmL⟩ : ∃ m : ℕ, (Q : ℚ) * mixedChartLeftCharge S μ = m := by
    rw [hLq]
    refine fastCharge_mul_den_natural (fun j => S.left.intercept j)
      (fun j => μ (Fin.castAdd S.right.count j)) Q (fun j => (hr.1 j).2.1.le) (fun j => ?_)
    rw [hQ]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun j => (S.left.intercept j).den)
      (Finset.mem_univ j)) _
  obtain ⟨mR, hmR⟩ : ∃ m : ℕ, (Q : ℚ) * mixedChartRightCharge S μ = m := by
    rw [hRq]
    refine fastCharge_mul_den_natural (fun j => S.right.intercept j)
      (fun j => μ (Fin.natAdd S.left.count j)) Q (fun j => (hr.2 j).2.1.le) (fun j => ?_)
    rw [hQ]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => (S.right.intercept j).den)
      (Finset.mem_univ j)) _
  have hdivL : mixedChartLeftCharge S μ / fastOmega S = (mL : ℚ) := by
    rw [hω, one_div, div_inv_eq_mul, mul_comm, hmL]
  have hdivR : mixedChartRightCharge S μ / fastOmega S = (mR : ℚ) := by
    rw [hω, one_div, div_inv_eq_mul, mul_comm, hmR]
  have hstepsL : fastDampingSteps S false μ = mL := by
    unfold fastDampingSteps
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdivL, Nat.floor_natCast]
  have hstepsR : fastDampingSteps S true μ = mR := by
    unfold fastDampingSteps
    simp only [↓reduceIte]
    rw [hdivR, Nat.floor_natCast]
  refine ⟨?_, ?_⟩
  · rw [hstepsL]
    exact ((div_eq_iff hωne).mp hdivL).symm
  · rw [hstepsR]
    exact ((div_eq_iff hωne).mp hdivR).symm

end Hilbert16.MixedLayers
