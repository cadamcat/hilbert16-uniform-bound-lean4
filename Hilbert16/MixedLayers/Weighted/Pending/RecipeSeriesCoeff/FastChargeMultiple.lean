import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.FastTerminalIndexVanish
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
/-!
# Endpoint charges are multiples of the damping step
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- A nonnegative rational times a natural number whose denominator divides it is a natural number. -/
private theorem fastRat_mul_nat_of_den_dvd (q : ℚ) (Q : ℕ) (hq : 0 ≤ q) (hd : q.den ∣ Q) :
    ∃ c : ℕ, q * (Q : ℚ) = (c : ℚ) := by
  obtain ⟨k, hk⟩ := hd
  refine ⟨q.num.toNat * k, ?_⟩
  have hnum : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hr : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  rw [hk]
  simp only [Nat.cast_mul]
  rw [hnum]
  linear_combination (k : ℚ) * hr

/-- A nonzero regrouped endpoint coefficient has a charge `τ` that is a natural multiple of the damping step `ω`, at least
`ω ℓ`. Source: `08-mixed.tex:773–775,1009–1022`. -/
theorem fastTerminalCoefficient_charge_multiple {S : MixedSpec} (h : S.damped = true) (r : ℕ) (τ : ℚ) (ℓ i : ℕ)
    (hne : fastTerminalCoefficient S r τ ℓ i ≠ fun _ => 0) :
    (τ : ℝ) = (fastOmega S : ℝ) * (⌊(τ : ℝ) / (fastOmega S : ℝ)⌋₊ : ℝ) ∧
      ℓ ≤ ⌊(τ : ℝ) / (fastOmega S : ℝ)⌋₊ := by
  have hr := S.damped_rates h
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = (∏ j, (S.left.intercept j).den) * ∏ j, (S.right.intercept j).den :=
    ⟨_, rfl⟩
  have hQpos : 0 < Q := by
    rw [hQ]
    exact Nat.mul_pos (Finset.prod_pos fun j _ => (S.left.intercept j).den_pos)
      (Finset.prod_pos fun j _ => (S.right.intercept j).den_pos)
  have hQne : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQpos.ne'
  have hω : fastOmega S = 1 / (Q : ℚ) := by
    rw [hQ]
    simp [fastOmega, Nat.cast_mul, Nat.cast_prod]
  have hωpos : (0 : ℚ) < fastOmega S := by
    rw [hω]
    exact one_div_pos.mpr (Nat.cast_pos.mpr hQpos)
  -- Every intercept is a natural multiple of `fastOmega S`.
  have hlI : ∀ j : Fin S.left.count, ∃ c : ℕ, S.left.intercept j = fastOmega S * c := by
    intro j
    obtain ⟨c, hc⟩ := fastRat_mul_nat_of_den_dvd (S.left.intercept j) Q (hr.1 j).2.1.le (by
      rw [hQ]
      exact dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem (fun i => (S.left.intercept i).den) (Finset.mem_univ j)) _)
    exact ⟨c, by rw [hω, ← hc]; field_simp⟩
  have hrI : ∀ j : Fin S.right.count, ∃ c : ℕ, S.right.intercept j = fastOmega S * c := by
    intro j
    obtain ⟨c, hc⟩ := fastRat_mul_nat_of_den_dvd (S.right.intercept j) Q (hr.2 j).2.1.le (by
      rw [hQ]
      exact dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun i => (S.right.intercept i).den) (Finset.mem_univ j)) _)
    exact ⟨c, by rw [hω, ← hc]; field_simp⟩
  choose cL hcL using hlI
  choose cR hcR using hrI
  -- The positive intercepts are at least `fastOmega S`, because the multiplier is a positive natural number.
  have hlQ : ∀ j, fastOmega S ≤ S.left.intercept j := by
    intro j
    have hc1 : 1 ≤ cL j := by
      rcases Nat.eq_zero_or_pos (cL j) with h0 | h0
      · exfalso
        have hz := hcL j
        rw [h0, Nat.cast_zero, mul_zero] at hz
        exact (hr.1 j).2.1.ne' hz
      · exact h0
    rw [hcL j]
    exact le_mul_of_one_le_right hωpos.le (by exact_mod_cast hc1)
  have hrQ : ∀ j, fastOmega S ≤ S.right.intercept j := by
    intro j
    have hc1 : 1 ≤ cR j := by
      rcases Nat.eq_zero_or_pos (cR j) with h0 | h0
      · exfalso
        have hz := hcR j
        rw [h0, Nat.cast_zero, mul_zero] at hz
        exact (hr.2 j).2.1.ne' hz
      · exact h0
    rw [hcR j]
    exact le_mul_of_one_le_right hωpos.le (by exact_mod_cast hc1)
  have hlR : ∀ j, (fastOmega S : ℝ) ≤ (S.left.intercept j : ℝ) := fun j => Rat.cast_le.mpr (hlQ j)
  have hrR : ∀ j, (fastOmega S : ℝ) ≤ (S.right.intercept j : ℝ) := fun j => Rat.cast_le.mpr (hrQ j)
  -- Every left and right endpoint charge is a natural multiple of `fastOmega S`.
  have hLk : ∀ μ : MixedFastIndex S, ∃ k : ℕ, mixedChartLeftCharge S μ = fastOmega S * k := by
    intro μ
    refine ⟨∑ j, cL j * μ (Fin.castAdd S.right.count j), ?_⟩
    have hLq : mixedChartLeftCharge S μ =
        ∑ j, S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ) := by
      simp [mixedChartLeftCharge, mixedLeftCost]
    rw [hLq, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcL j, Nat.cast_mul]
    ring
  have hRk : ∀ ν : MixedFastIndex S, ∃ k : ℕ, mixedChartRightCharge S ν = fastOmega S * k := by
    intro ν
    refine ⟨∑ j, cR j * ν (Fin.natAdd S.left.count j), ?_⟩
    have hRq : mixedChartRightCharge S ν =
        ∑ j, S.right.intercept j * (ν (Fin.natAdd S.left.count j) : ℚ) := by
      simp [mixedChartRightCharge, mixedRightCost]
    rw [hRq, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcR j, Nat.cast_mul]
    ring
  -- A nonzero coefficient forces the endpoint index to be allowed at the damping step `fastOmega S`.
  have hallowed : fastRecipeIndexAllowed S (fastOmega S : ℝ) (r, τ, ℓ, i) := by
    by_contra hno
    exact hne (fastTerminalCoefficient_eq_zero_of_index h (fastOmega S : ℝ) (fastOmega_pos S)
      hlR hrR (r, τ, ℓ, i) hno)
  obtain ⟨⟨μ, ν, hτ0⟩, hlt⟩ := hallowed
  have hτ : mixedChartLeftCharge S μ + mixedChartRightCharge S ν = τ := hτ0
  have hlt' : (fastOmega S : ℝ) * (ℓ : ℝ) ≤ (τ : ℝ) := hlt
  obtain ⟨kL, hkL⟩ := hLk μ
  obtain ⟨kR, hkR⟩ := hRk ν
  obtain ⟨k, hτk⟩ : ∃ k : ℕ, τ = fastOmega S * (k : ℚ) :=
    ⟨kL + kR, by rw [← hτ, hkL, hkR]; push_cast; ring⟩
  have hωR : (0 : ℝ) < (fastOmega S : ℝ) := fastOmega_pos S
  have hτR : (τ : ℝ) = (fastOmega S : ℝ) * (k : ℝ) := by
    rw [hτk]
    norm_cast
  have hfl : ⌊(τ : ℝ) / (fastOmega S : ℝ)⌋₊ = k := by
    rw [hτR, mul_div_cancel_left₀ _ hωR.ne', Nat.floor_natCast]
  refine ⟨by rw [hfl]; exact hτR, ?_⟩
  rw [hfl]
  exact_mod_cast le_of_mul_le_mul_left (hlt'.trans_eq hτR) hωR

end Hilbert16.MixedLayers
