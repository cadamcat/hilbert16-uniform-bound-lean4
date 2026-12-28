import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
/-!
# Damping steps are additive

For a fast-damping substitution every layer charge is a nonnegative multiple of the charge step `ω`, so the number of
damping steps `⌊charge / ω⌋` of a fast index is additive, and the steps of an endpoint pair are the output steps of
its output index plus the input steps of its input index.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination


/-- The product of the intercept denominators, so that `fastOmega S = 1 / P`. -/
private def stepsAdd_den (Sp : MixedSpec) : ℕ :=
  (∏ j, (Sp.left.intercept j).den) * ∏ j, (Sp.right.intercept j).den

private theorem stepsAdd_fastOmega_eq (Sp : MixedSpec) :
    fastOmega Sp = 1 / ((stepsAdd_den Sp : ℕ) : ℚ) := by
  simp [fastOmega, stepsAdd_den]

/-- A rational with denominator dividing the product of the denominators of a finite family becomes an
integer after multiplication by that product. -/
private theorem stepsAdd_prod_den_int {d : ℕ} (f : Fin d → ℚ) (i : Fin d) :
    ∃ z : ℤ, ((∏ j : Fin d, (f j).den : ℕ) : ℚ) * f i = (z : ℚ) := by
  have hdvd : (f i).den ∣ ∏ j : Fin d, (f j).den :=
    Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ i)
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨(f i).num * (q : ℤ), ?_⟩
  have key : f i * ((f i).den : ℚ) = ((f i).num : ℚ) := Rat.mul_den_eq_num (f i)
  rw [hq]
  push_cast
  linear_combination (q : ℚ) * key

private theorem stepsAdd_left_int (Sp : MixedSpec) (μ : MixedFastIndex Sp) :
    ∃ z : ℤ, ((stepsAdd_den Sp : ℕ) : ℚ) * mixedChartLeftCharge Sp μ = (z : ℚ) := by
  choose zL hzL using stepsAdd_prod_den_int Sp.left.intercept
  refine ⟨∑ j, zL j * ((∏ k, (Sp.right.intercept k).den : ℕ) : ℤ) *
    (μ (Fin.castAdd Sp.right.count j) : ℤ), ?_⟩
  unfold mixedChartLeftCharge mixedLeftCost stepsAdd_den
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, Nat.cast_mul, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h1 := hzL j
  push_cast at h1 ⊢
  linear_combination ((∏ k, ((Sp.right.intercept k).den : ℚ)) *
    (μ (Fin.castAdd Sp.right.count j) : ℚ)) * h1

private theorem stepsAdd_right_int (Sp : MixedSpec) (μ : MixedFastIndex Sp) :
    ∃ z : ℤ, ((stepsAdd_den Sp : ℕ) : ℚ) * mixedChartRightCharge Sp μ = (z : ℚ) := by
  choose zR hzR using stepsAdd_prod_den_int Sp.right.intercept
  refine ⟨∑ j, ((∏ k, (Sp.left.intercept k).den : ℕ) : ℤ) * zR j *
    (μ (Fin.natAdd Sp.left.count j) : ℤ), ?_⟩
  unfold mixedChartRightCharge mixedRightCost stepsAdd_den
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, Nat.cast_mul, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h1 := hzR j
  push_cast at h1 ⊢
  linear_combination ((∏ k, ((Sp.left.intercept k).den : ℚ)) *
    (μ (Fin.natAdd Sp.left.count j) : ℚ)) * h1

/-- A nonnegative charge that is an integer multiple of the denominator product is a natural number
multiple of `fastOmega`. -/
private theorem stepsAdd_nat_of_int {Sp : MixedSpec} {x : ℚ} {z : ℤ}
    (hz : ((stepsAdd_den Sp : ℕ) : ℚ) * x = (z : ℚ)) (hx : 0 ≤ x) :
    ∃ n : ℕ, x / fastOmega Sp = n := by
  have hzn : (0 : ℤ) ≤ z := by
    have h0 : (0 : ℚ) ≤ (z : ℚ) := by
      rw [← hz]
      exact mul_nonneg (Nat.cast_nonneg _) hx
    exact_mod_cast h0
  have h1 : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hzn
  have h2 : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by exact_mod_cast h1
  refine ⟨z.toNat, ?_⟩
  rw [stepsAdd_fastOmega_eq, div_div_eq_mul_div, div_one, mul_comm, hz, h2]

private theorem stepsAdd_left_nonneg {S : MixedSpec} (h : S.damped = true) (μ : MixedFastIndex S) :
    0 ≤ mixedChartLeftCharge S μ := by
  have hd := S.damped_rates h
  unfold mixedChartLeftCharge mixedLeftCost
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hd.1 j).2.1.le (Nat.cast_nonneg _)

private theorem stepsAdd_right_nonneg {S : MixedSpec} (h : S.damped = true) (μ : MixedFastIndex S) :
    0 ≤ mixedChartRightCharge S μ := by
  have hd := S.damped_rates h
  unfold mixedChartRightCharge mixedRightCost
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hd.2 j).2.1.le (Nat.cast_nonneg _)

private theorem stepsAdd_left_nat {S : MixedSpec} (h : S.damped = true) (μ : MixedFastIndex S) :
    ∃ n : ℕ, mixedChartLeftCharge S μ / fastOmega S = n := by
  obtain ⟨z, hz⟩ := stepsAdd_left_int S μ
  exact stepsAdd_nat_of_int hz (stepsAdd_left_nonneg h μ)

private theorem stepsAdd_right_nat {S : MixedSpec} (h : S.damped = true) (μ : MixedFastIndex S) :
    ∃ n : ℕ, mixedChartRightCharge S μ / fastOmega S = n := by
  obtain ⟨z, hz⟩ := stepsAdd_right_int S μ
  exact stepsAdd_nat_of_int hz (stepsAdd_right_nonneg h μ)

private theorem stepsAdd_left_add (S : MixedSpec) (μ ν : MixedFastIndex S) :
    mixedChartLeftCharge S (μ + ν) = mixedChartLeftCharge S μ + mixedChartLeftCharge S ν := by
  simp [mixedChartLeftCharge, mixedLeftCost, Pi.add_apply, Nat.cast_add, mul_add,
    Finset.sum_add_distrib]

private theorem stepsAdd_right_add (S : MixedSpec) (μ ν : MixedFastIndex S) :
    mixedChartRightCharge S (μ + ν) = mixedChartRightCharge S μ + mixedChartRightCharge S ν := by
  simp [mixedChartRightCharge, mixedRightCost, Pi.add_apply, Nat.cast_add, mul_add,
    Finset.sum_add_distrib]

/-- Floor of a sum of two rationals that are natural numbers after division by `ω`. -/
private theorem stepsAdd_floor_add {x y ω : ℚ} {m n : ℕ} (hx : x / ω = m) (hy : y / ω = n) :
    ⌊(x + y) / ω⌋₊ = ⌊x / ω⌋₊ + ⌊y / ω⌋₊ := by
  rw [add_div, hx, hy, ← Nat.cast_add, Nat.floor_natCast, Nat.floor_natCast, Nat.floor_natCast]

/-- For a fast-damping substitution the damping steps of fast indices are additive, and the steps of an endpoint pair
split into the output steps of the output index and the input steps of the input index. -/
theorem fastSteps_additive {S : MixedSpec} (h : S.damped = true) :
    (∀ (input : Bool) (κ κ' : MixedFastIndex S),
      fastDampingSteps S input (κ + κ') = fastDampingSteps S input κ + fastDampingSteps S input κ') ∧
    ∀ μ : MixedFastIndex S × MixedFastIndex S,
      fastPairSteps S μ = fastDampingSteps S false μ.1 + fastDampingSteps S true μ.2 := by
  refine ⟨fun input κ κ' => ?_, fun μ => ?_⟩
  · cases input
    · obtain ⟨m, hm⟩ := stepsAdd_left_nat h κ
      obtain ⟨n, hn⟩ := stepsAdd_left_nat h κ'
      simp only [fastDampingSteps, Bool.false_eq_true, ↓reduceIte, stepsAdd_left_add]
      exact stepsAdd_floor_add hm hn
    · obtain ⟨m, hm⟩ := stepsAdd_right_nat h κ
      obtain ⟨n, hn⟩ := stepsAdd_right_nat h κ'
      simp only [fastDampingSteps, ↓reduceIte, stepsAdd_right_add]
      exact stepsAdd_floor_add hm hn
  · obtain ⟨m, hm⟩ := stepsAdd_left_nat h μ.1
    obtain ⟨n, hn⟩ := stepsAdd_right_nat h μ.2
    simp only [fastPairSteps, fastDampingSteps, Bool.false_eq_true, ↓reduceIte]
    exact stepsAdd_floor_add hm hn

end Hilbert16.MixedLayers
