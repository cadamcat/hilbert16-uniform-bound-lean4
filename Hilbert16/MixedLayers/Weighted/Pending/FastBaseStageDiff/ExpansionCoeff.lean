import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.StepsAdditive
import Hilbert16.MixedLayers.Weighted.Pending.FastCoefficientPowerCf
/-!
# Coefficients of the charge-term expansion

The weighted arrays of the balanced quotient `β κ X^κ D^{s(κ) - 1}`, of the output layer `O κ X^κ D^{s(κ)}` and of the
input layer `I κ X^κ D^{s'(κ)}` have coefficient powers and products that are the unweighted ones times the weight of
the index, with the power `D^{s(μ) - ℓ}` after `ℓ` balanced factors; the unweighted product vanishes unless
`ℓ ≤ s(μ)`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-! ### The damping steps of a fast-damping substitution are additive -/

private theorem prod_den_mul_rat_eq_int {d : ℕ} (f : Fin d → ℚ) (i : Fin d) :
    ∃ z : ℤ, ((∏ j : Fin d, (f j).den : ℕ) : ℚ) * f i = (z : ℚ) := by
  obtain ⟨q_div, hq_div⟩ :=
    Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ i)
  refine ⟨(f i).num * (q_div : ℤ), ?_⟩
  have hden : ((f i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f i).den_ne_zero
  calc
    ((∏ j : Fin d, (f j).den : ℕ) : ℚ) * f i =
        (((f i).den * q_div : ℕ) : ℚ) * ((f i).num / (f i).den) := by
      rw [hq_div, (f i).num_div_den]
    _ = (((f i).num : ℚ) / ((f i).den : ℚ) * ((f i).den : ℚ)) * (q_div : ℚ) := by
      push_cast
      ring
    _ = ((f i).num * (q_div : ℤ) : ℤ) := by
      rw [div_mul_cancel₀ _ hden]
      push_cast
      ring

private def chargeDen (Sp : MixedSpec) : ℕ :=
  (∏ j, (Sp.left.intercept j).den) * ∏ j, (Sp.right.intercept j).den

private theorem chargeDen_pos (Sp : MixedSpec) : 0 < chargeDen Sp := by
  unfold chargeDen
  exact Nat.mul_pos
    (Finset.prod_pos fun j _ => (Sp.left.intercept j).den_pos)
    (Finset.prod_pos fun j _ => (Sp.right.intercept j).den_pos)

private theorem fastOmega_eq_inv_chargeDen (Sp : MixedSpec) :
    fastOmega Sp = 1 / (chargeDen Sp : ℚ) := by
  unfold fastOmega chargeDen
  push_cast
  rfl

private theorem leftCharge_mul_chargeDen_eq_int (Sp : MixedSpec) (μ : MixedFastIndex Sp) :
    ∃ z : ℤ, (chargeDen Sp : ℚ) * mixedChartLeftCharge Sp μ = (z : ℚ) := by
  choose zL hzL using prod_den_mul_rat_eq_int Sp.left.intercept
  let pR : ℕ := ∏ j, (Sp.right.intercept j).den
  refine ⟨∑ j, zL j * (pR : ℤ) * (μ (Fin.castAdd Sp.right.count j) : ℤ), ?_⟩
  unfold mixedChartLeftCharge mixedLeftCost chargeDen
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h1 := hzL j
  calc
    (((∏ i, (Sp.left.intercept i).den) * pR : ℕ) : ℚ) *
        (Sp.left.intercept j * (μ (Fin.castAdd Sp.right.count j) : ℚ)) =
      (((∏ i, (Sp.left.intercept i).den : ℕ) : ℚ) * Sp.left.intercept j) *
        (pR : ℚ) * (μ (Fin.castAdd Sp.right.count j) : ℚ) := by
      push_cast; ring
    _ = ((zL j * (pR : ℤ) * (μ (Fin.castAdd Sp.right.count j) : ℤ) : ℤ) : ℚ) := by
      rw [h1]; push_cast; ring

private theorem rightCharge_mul_chargeDen_eq_int (Sp : MixedSpec) (μ : MixedFastIndex Sp) :
    ∃ z : ℤ, (chargeDen Sp : ℚ) * mixedChartRightCharge Sp μ = (z : ℚ) := by
  choose zR hzR using prod_den_mul_rat_eq_int Sp.right.intercept
  let pL : ℕ := ∏ j, (Sp.left.intercept j).den
  refine ⟨∑ j, (pL : ℤ) * zR j * (μ (Fin.natAdd Sp.left.count j) : ℤ), ?_⟩
  unfold mixedChartRightCharge mixedRightCost chargeDen
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h1 := hzR j
  calc
    ((pL * ∏ i, (Sp.right.intercept i).den : ℕ) : ℚ) *
        (Sp.right.intercept j * (μ (Fin.natAdd Sp.left.count j) : ℚ)) =
      (pL : ℚ) * (((∏ i, (Sp.right.intercept i).den : ℕ) : ℚ) * Sp.right.intercept j) *
        (μ (Fin.natAdd Sp.left.count j) : ℚ) := by
      push_cast; ring
    _ = (((pL : ℤ) * zR j * (μ (Fin.natAdd Sp.left.count j) : ℤ) : ℤ) : ℚ) := by
      rw [h1]; push_cast; ring

private theorem leftCharge_add (Sp : MixedSpec) (μ ν : MixedFastIndex Sp) :
    mixedChartLeftCharge Sp (μ + ν) = mixedChartLeftCharge Sp μ + mixedChartLeftCharge Sp ν := by
  simp [mixedChartLeftCharge, mixedLeftCost, Pi.add_apply, Nat.cast_add, mul_add,
    Finset.sum_add_distrib]

private theorem rightCharge_add (Sp : MixedSpec) (μ ν : MixedFastIndex Sp) :
    mixedChartRightCharge Sp (μ + ν) = mixedChartRightCharge Sp μ + mixedChartRightCharge Sp ν := by
  simp [mixedChartRightCharge, mixedRightCost, Pi.add_apply, Nat.cast_add, mul_add,
    Finset.sum_add_distrib]

private theorem leftCharge_nonneg (Sp : MixedSpec) (hSp : Sp.damped = true) (μ : MixedFastIndex Sp) :
    0 ≤ mixedChartLeftCharge Sp μ := by
  have hd := Sp.damped_rates hSp
  simp only [mixedChartLeftCharge, mixedLeftCost]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hd.1 j).2.1.le (Nat.cast_nonneg _)

private theorem rightCharge_nonneg (Sp : MixedSpec) (hSp : Sp.damped = true) (μ : MixedFastIndex Sp) :
    0 ≤ mixedChartRightCharge Sp μ := by
  have hd := Sp.damped_rates hSp
  simp only [mixedChartRightCharge, mixedRightCost]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hd.2 j).2.1.le (Nat.cast_nonneg _)

private theorem leftCharge_div_omega_eq_nat (Sp : MixedSpec) (hSp : Sp.damped = true)
    (μ : MixedFastIndex Sp) :
    ∃ N : ℕ, mixedChartLeftCharge Sp μ / fastOmega Sp = (N : ℚ) := by
  have hP : (0 : ℚ) < (chargeDen Sp : ℚ) := by exact_mod_cast chargeDen_pos Sp
  have hinv : (1 / (chargeDen Sp : ℚ))⁻¹ = (chargeDen Sp : ℚ) := by
    rw [inv_div]
    simp
  obtain ⟨z, hz⟩ := leftCharge_mul_chargeDen_eq_int Sp μ
  have hz0 : (0 : ℚ) ≤ (z : ℚ) := by
    rw [← hz]
    exact mul_nonneg hP.le (leftCharge_nonneg Sp hSp μ)
  refine ⟨z.toNat, ?_⟩
  have hval : mixedChartLeftCharge Sp μ / fastOmega Sp =
      (chargeDen Sp : ℚ) * mixedChartLeftCharge Sp μ := by
    rw [fastOmega_eq_inv_chargeDen, div_eq_mul_inv, hinv, mul_comm]
  rw [hval, hz]
  rw [← Int.cast_natCast (R := ℚ) z.toNat, Int.toNat_of_nonneg (by exact_mod_cast hz0)]

private theorem rightCharge_div_omega_eq_nat (Sp : MixedSpec) (hSp : Sp.damped = true)
    (μ : MixedFastIndex Sp) :
    ∃ N : ℕ, mixedChartRightCharge Sp μ / fastOmega Sp = (N : ℚ) := by
  have hP : (0 : ℚ) < (chargeDen Sp : ℚ) := by exact_mod_cast chargeDen_pos Sp
  have hinv : (1 / (chargeDen Sp : ℚ))⁻¹ = (chargeDen Sp : ℚ) := by
    rw [inv_div]
    simp
  obtain ⟨z, hz⟩ := rightCharge_mul_chargeDen_eq_int Sp μ
  have hz0 : (0 : ℚ) ≤ (z : ℚ) := by
    rw [← hz]
    exact mul_nonneg hP.le (rightCharge_nonneg Sp hSp μ)
  refine ⟨z.toNat, ?_⟩
  have hval : mixedChartRightCharge Sp μ / fastOmega Sp =
      (chargeDen Sp : ℚ) * mixedChartRightCharge Sp μ := by
    rw [fastOmega_eq_inv_chargeDen, div_eq_mul_inv, hinv, mul_comm]
  rw [hval, hz]
  rw [← Int.cast_natCast (R := ℚ) z.toNat, Int.toNat_of_nonneg (by exact_mod_cast hz0)]

private theorem dampingSteps_add_of (Sp : MixedSpec) (f : MixedFastIndex Sp → ℚ)
    (hf : ∀ μ ν, f (μ + ν) = f μ + f ν)
    (hint : ∀ μ, ∃ N : ℕ, f μ / fastOmega Sp = (N : ℚ)) (μ ν : MixedFastIndex Sp) :
    ⌊f (μ + ν) / fastOmega Sp⌋₊ = ⌊f μ / fastOmega Sp⌋₊ + ⌊f ν / fastOmega Sp⌋₊ := by
  obtain ⟨N1, h1⟩ := hint μ
  obtain ⟨N2, h2⟩ := hint ν
  obtain ⟨N3, h3⟩ := hint (μ + ν)
  have hN : (N3 : ℚ) = (N1 : ℚ) + (N2 : ℚ) := by
    rw [← h3, hf μ ν, add_div, h1, h2]
  have hN' : N3 = N1 + N2 := by exact_mod_cast hN
  rw [h3, h1, h2, hN', Nat.floor_natCast, Nat.floor_natCast, Nat.floor_natCast]

private theorem fastDampingSteps_add (Sp : MixedSpec) (hSp : Sp.damped = true) (input : Bool)
    (μ ν : MixedFastIndex Sp) :
    fastDampingSteps Sp input (μ + ν) =
      fastDampingSteps Sp input μ + fastDampingSteps Sp input ν := by
  cases input
  · simpa only [fastDampingSteps, Bool.false_eq_true, ↓reduceIte] using
      dampingSteps_add_of Sp (fun μ => mixedChartLeftCharge Sp μ) (leftCharge_add Sp)
        (leftCharge_div_omega_eq_nat Sp hSp) μ ν
  · simpa only [fastDampingSteps, ↓reduceIte] using
      dampingSteps_add_of Sp (fun μ => mixedChartRightCharge Sp μ) (rightCharge_add Sp)
        (rightCharge_div_omega_eq_nat Sp hSp) μ ν

private theorem fastDampingSteps_zero (Sp : MixedSpec) (input : Bool) :
    fastDampingSteps Sp input 0 = 0 := by
  unfold fastDampingSteps
  have h0 : (if input then mixedChartRightCharge Sp 0 else mixedChartLeftCharge Sp 0) = 0 := by
    cases input <;>
      simp [mixedChartLeftCharge, mixedChartRightCharge, mixedLeftCost, mixedRightCost]
  rw [h0, zero_div, Nat.floor_zero]

/-! ### Weights and coefficient products -/

private theorem fastMonomial_add {n : ℕ} (X : ComplexSpace n) (μ ν : Fin n → ℕ) :
    fastMonomial X (μ + ν) = fastMonomial X μ * fastMonomial X ν := by
  unfold fastMonomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => pow_add _ _ _

private theorem cf_apply_eq {n : ℕ} (A : FastSeries n) (d : Fin n →₀ ℕ) :
    cf A ⇑d = MvPowerSeries.coeff d A := by
  rw [cf, Finsupp.equivFunOnFinite_symm_coe]

private theorem ser_fastCoefficientPower {S : MixedSpec} (f : MixedFastIndex S → ℂ) (ell : ℕ) :
    ser (fastCoefficientPower f ell) = ser f ^ ell := by
  apply MvPowerSeries.ext
  intro d
  rw [← cf_apply_eq (ser (fastCoefficientPower f ell)) d, cf_ser,
    fastCoefficientPower_eq_cf, cf_apply_eq]

private theorem cf_mul_apply {n : ℕ} (A B : FastSeries n) (μ : Fin n → ℕ) :
    cf (A * B) μ =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        cf A ⇑p.1 * cf B ⇑p.2 := by
  rw [cf, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← cf_apply_eq A p.1, ← cf_apply_eq B p.2]

private theorem cf_mul_apply_finsupp {n : ℕ} (A B : FastSeries n) (d : Fin n →₀ ℕ) :
    cf (A * B) ⇑d = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, cf A ⇑p.1 * cf B ⇑p.2 := by
  rw [cf, Finsupp.equivFunOnFinite_symm_coe, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← cf_apply_eq A p.1, ← cf_apply_eq B p.2]

private theorem ser_mul_weight {S : MixedSpec} (W f : MixedFastIndex S → ℂ) :
    ser (fun κ => f κ * W κ) = wderiv W (ser f) := by
  apply MvPowerSeries.ext
  intro d
  rw [← cf_apply_eq (ser fun κ => f κ * W κ) d, cf_ser,
    ← cf_apply_eq (wderiv W (ser f)) d, cf_wderiv, cf_ser]
  ring

private theorem wderiv_mul_of_mul {n : ℕ} {W : (Fin n → ℕ) → ℂ}
    (hW : ∀ μ ν : Fin n → ℕ, W (μ + ν) = W μ * W ν) (s t : FastSeries n) :
    wderiv W (s * t) = wderiv W s * wderiv W t := by
  classical
  apply MvPowerSeries.ext
  intro d
  have hL : MvPowerSeries.coeff d (wderiv W (s * t)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, W (⇑d) * (cf s ⇑p.1 * cf t ⇑p.2) := by
    rw [← cf_apply_eq (wderiv W (s * t)) d, cf_wderiv, cf_mul_apply_finsupp, Finset.mul_sum]
  have hR : MvPowerSeries.coeff d (wderiv W s * wderiv W t) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        (W (⇑p.1) * cf s ⇑p.1) * (W (⇑p.2) * cf t ⇑p.2) := by
    rw [← cf_apply_eq (wderiv W s * wderiv W t) d, cf_mul_apply_finsupp]
    simp only [cf_wderiv]
  rw [hL, hR]
  apply Finset.sum_congr rfl
  intro p hp
  have hpq : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hpq]
  have hWp : W (⇑(p.1 + p.2)) = W (⇑p.1) * W (⇑p.2) := by
    rw [show (⇑(p.1 + p.2) : Fin n → ℕ) = ⇑p.1 + ⇑p.2 from by
      simp only [Finsupp.coe_add], hW]
  rw [hWp]
  ring

private theorem wderiv_pow_of_mul {n : ℕ} {W : (Fin n → ℕ) → ℂ} (hW0 : W 0 = 1)
    (hW : ∀ μ ν : Fin n → ℕ, W (μ + ν) = W μ * W ν) (s : FastSeries n) (r : ℕ) :
    wderiv W (s ^ r) = (wderiv W s) ^ r := by
  induction r with
  | zero =>
      apply MvPowerSeries.ext
      intro d
      rw [pow_zero, pow_zero, MvPowerSeries.coeff_one]
      have hw : MvPowerSeries.coeff d (wderiv W (1 : FastSeries n)) =
          W (⇑d) * (if d = 0 then 1 else 0) := by
        rw [← cf_apply_eq (wderiv W (1 : FastSeries n)) d, cf_wderiv]
        have hone : cf (1 : FastSeries n) ⇑d = if d = 0 then 1 else 0 := by
          rw [cf, Finsupp.equivFunOnFinite_symm_coe, MvPowerSeries.coeff_one]
        rw [hone]
      rw [hw]
      by_cases hd : d = 0
      · subst hd
        simp [hW0]
      · simp [hd]
  | succ r ih =>
      rw [pow_succ, wderiv_mul_of_mul hW, ih, pow_succ]

/- Proof sketch. Write `s := fastDampingSteps S false`, `s' := fastDampingSteps S true`; both are additive
(`fastSteps_additive h`, StepsAdditive.lean), and `fastMonomial X (κ + κ') = fastMonomial X κ * fastMonomial X κ'`
(`Finset.prod_mul_distrib`, `pow_add`). Coefficient products are antidiagonal sums: `mixedCoefficientProduct_eq_cf`,
`fastCoefficientPower_eq_cf`, `MvPowerSeries.coeff_mul`, and `ser (fun μ => cf s μ) = s`, so
`fastCoefficientPower f (ell + 1) = mixedCoefficientProduct f (fastCoefficientPower f ell)` and the products are
associative (`mul_assoc` on `ser`).
(3) Input: the weight `w' κ := fastMonomial X κ * D ^ s' κ` is multiplicative (`w' 0 = 1`), hence each antidiagonal
term of `(ser (I * w'))^r` at `μ` is the corresponding term of `(ser I)^r` times `w' μ`; induction on `r`.
(1)+(2) Output: prove by induction on `ell`, for all `μ`, both
`Y_ell μ := mixedCoefficientProduct (fastCoefficientPower b ell) o μ = mixedCoefficientProduct (fastCoefficientPower β ell) O μ * X^μ * D^(s μ - ell)`
and `mixedCoefficientProduct (fastCoefficientPower β ell) O μ ≠ 0 → ell ≤ s μ`, where `b κ := β κ X^κ D^(s κ - 1)`,
`o κ := O κ X^κ D^(s κ)`. Step: `Y_{ell+1} = mixedCoefficientProduct b Y_ell` (associativity); in the antidiagonal sum
over `κ + κ' = μ`, a term with `β κ ≠ 0` and a nonzero unweighted `Y_ell κ'` has `1 ≤ s κ` (`hβs`) and `ell ≤ s κ'`, so
`(s κ - 1) + (s κ' - ell) = s μ - (ell + 1)` and the term is the unweighted term times `X^μ D^(s μ - (ell+1))`;
the other terms vanish on both sides. The support claim follows from the same expansion (a nonzero sum has a nonzero
term, and then `ell + 1 ≤ s κ + s κ' = s μ`). -/
/-- Coefficients of the expansion of a charge term: weighted coefficient products and powers are the unweighted ones
times the weight of the index, with `D^{s(μ) - ℓ}` after `ℓ` balanced factors, which vanish unless `ℓ ≤ s(μ)`. -/
theorem fastChargeExpansion_coeff {S : MixedSpec} (h : S.damped = true) (β O I : MixedFastIndex S → ℂ)
    (X : ComplexSpace (S.left.count + S.right.count)) (Dv : ℂ)
    (hβs : ∀ κ, β κ ≠ 0 → 1 ≤ fastDampingSteps S false κ) (ell r : ℕ) (μ : MixedFastIndex S) :
    mixedCoefficientProduct
        (fastCoefficientPower (fun κ => β κ * fastMonomial X κ * Dv ^ (fastDampingSteps S false κ - 1)) ell)
        (fun κ => O κ * fastMonomial X κ * Dv ^ fastDampingSteps S false κ) μ =
      mixedCoefficientProduct (fastCoefficientPower β ell) O μ * fastMonomial X μ *
        Dv ^ (fastDampingSteps S false μ - ell) ∧
    (mixedCoefficientProduct (fastCoefficientPower β ell) O μ ≠ 0 → ell ≤ fastDampingSteps S false μ) ∧
    fastCoefficientPower (fun κ => I κ * fastMonomial X κ * Dv ^ fastDampingSteps S true κ) r μ =
      fastCoefficientPower I r μ * fastMonomial X μ * Dv ^ fastDampingSteps S true μ := by
  classical
  set s : MixedFastIndex S → ℕ := fastDampingSteps S false with hs
  set s' : MixedFastIndex S → ℕ := fastDampingSteps S true with hs'
  set b : MixedFastIndex S → ℂ := fun κ => β κ * fastMonomial X κ * Dv ^ (s κ - 1) with hb
  set o : MixedFastIndex S → ℂ := fun κ => O κ * fastMonomial X κ * Dv ^ s κ with ho
  set i : MixedFastIndex S → ℂ := fun κ => I κ * fastMonomial X κ * Dv ^ s' κ with hi
  have hadd : ∀ a c : MixedFastIndex S, s (a + c) = s a + s c := by
    intro a c
    rw [hs]
    exact fastDampingSteps_add S h false a c
  have hadd' : ∀ a c : MixedFastIndex S, s' (a + c) = s' a + s' c := by
    intro a c
    rw [hs']
    exact fastDampingSteps_add S h true a c
  have hβs' : ∀ κ : MixedFastIndex S, β κ ≠ 0 → 1 ≤ s κ := by
    intro κ hκ
    rw [hs]
    exact hβs κ hκ
  have key : ∀ e : ℕ,
      (∀ ν : MixedFastIndex S,
        mixedCoefficientProduct (fastCoefficientPower b e) o ν =
          mixedCoefficientProduct (fastCoefficientPower β e) O ν * fastMonomial X ν * Dv ^ (s ν - e)) ∧
      (∀ ν : MixedFastIndex S,
        mixedCoefficientProduct (fastCoefficientPower β e) O ν ≠ 0 → e ≤ s ν) := by
    intro e
    induction e with
    | zero =>
        constructor
        · intro ν
          have hb0 : ser (fastCoefficientPower b 0) = (1 : FastSeries (S.left.count + S.right.count)) := by
            rw [ser_fastCoefficientPower, pow_zero]
          have hβ0 : ser (fastCoefficientPower β 0) = (1 : FastSeries (S.left.count + S.right.count)) := by
            rw [ser_fastCoefficientPower, pow_zero]
          rw [mixedCoefficientProduct_eq_cf, hb0, one_mul, cf_ser,
            mixedCoefficientProduct_eq_cf, hβ0, one_mul, cf_ser]
          simp only [ho, Nat.sub_zero]
        · intro ν _
          exact Nat.zero_le _
    | succ e ih =>
        obtain ⟨ihA, ihB⟩ := ih
        -- expansion of the unweighted output product as an antidiagonal sum
        have hR : ∀ ν : MixedFastIndex S,
            mixedCoefficientProduct (fastCoefficientPower β (e + 1)) O ν =
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm ν),
                β ⇑p.1 *
                  mixedCoefficientProduct (fastCoefficientPower β e) O ⇑p.2 := by
          intro ν
          rw [mixedCoefficientProduct_eq_cf, ser_fastCoefficientPower, pow_succ', mul_assoc,
            cf_mul_apply]
          apply Finset.sum_congr rfl
          intro p hp
          rw [cf_ser, show cf (ser β ^ e * ser O) ⇑p.2 =
              mixedCoefficientProduct (fastCoefficientPower β e) O ⇑p.2 by
            rw [← ser_fastCoefficientPower, ← mixedCoefficientProduct_eq_cf]]
        constructor
        · intro ν
          have hL : mixedCoefficientProduct (fastCoefficientPower b (e + 1)) o ν =
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm ν),
                b ⇑p.1 *
                  (mixedCoefficientProduct (fastCoefficientPower β e) O ⇑p.2 *
                    fastMonomial X ⇑p.2 * Dv ^ (s ⇑p.2 - e)) := by
            rw [mixedCoefficientProduct_eq_cf, ser_fastCoefficientPower, pow_succ', mul_assoc,
              cf_mul_apply]
            apply Finset.sum_congr rfl
            intro p hp
            rw [cf_ser, show cf (ser b ^ e * ser o) ⇑p.2 =
                mixedCoefficientProduct (fastCoefficientPower b e) o ⇑p.2 by
              rw [← ser_fastCoefficientPower, ← mixedCoefficientProduct_eq_cf],
              ihA ⇑p.2]
          have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm ν),
              b ⇑p.1 *
                  (mixedCoefficientProduct (fastCoefficientPower β e) O ⇑p.2 *
                    fastMonomial X ⇑p.2 * Dv ^ (s ⇑p.2 - e)) =
                β ⇑p.1 *
                  mixedCoefficientProduct (fastCoefficientPower β e) O ⇑p.2 *
                  fastMonomial X ν * Dv ^ (s ν - (e + 1)) := by
            intro p hp
            have hpq : p.1 + p.2 = Finsupp.equivFunOnFinite.symm ν :=
              Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            have hidx : (⇑p.1 : MixedFastIndex S) + ⇑p.2 = ν := by
              rw [← Finsupp.coe_add, hpq]
              simp
            have hsum : s ν = s ⇑p.1 + s ⇑p.2 := by
              rw [← hidx, hadd]
            by_cases hβ : β ⇑p.1 = 0
            · rw [show b ⇑p.1 = 0 by simp [hb, hβ], hβ]
              ring
            · by_cases hP : mixedCoefficientProduct (fastCoefficientPower β e) O ⇑p.2 = 0
              · rw [hP]
                ring
              · have hk1 : 1 ≤ s ⇑p.1 := hβs' _ hβ
                have hk2 : e ≤ s ⇑p.2 := ihB _ hP
                have hDv : s ⇑p.1 - 1 + (s ⇑p.2 - e) = s ν - (e + 1) := by
                  omega
                have hX : fastMonomial X ⇑p.1 * fastMonomial X ⇑p.2 = fastMonomial X ν := by
                  rw [← fastMonomial_add, hidx]
                rw [show b ⇑p.1 =
                    β ⇑p.1 * fastMonomial X ⇑p.1 * Dv ^ (s ⇑p.1 - 1) by simp [hb]]
                calc
                  β ⇑p.1 * fastMonomial X ⇑p.1 * Dv ^ (s ⇑p.1 - 1) *
                      (mixedCoefficientProduct (fastCoefficientPower β e) O ⇑p.2 *
                        fastMonomial X ⇑p.2 * Dv ^ (s ⇑p.2 - e)) =
                    β ⇑p.1 * mixedCoefficientProduct (fastCoefficientPower β e) O ⇑p.2 *
                      (fastMonomial X ⇑p.1 * fastMonomial X ⇑p.2) *
                      (Dv ^ (s ⇑p.1 - 1) * Dv ^ (s ⇑p.2 - e)) := by ring
                  _ = β ⇑p.1 * mixedCoefficientProduct (fastCoefficientPower β e) O ⇑p.2 *
                      fastMonomial X ν * Dv ^ (s ⇑p.1 - 1 + (s ⇑p.2 - e)) := by
                        rw [hX, pow_add]
                  _ = β ⇑p.1 * mixedCoefficientProduct (fastCoefficientPower β e) O ⇑p.2 *
                      fastMonomial X ν * Dv ^ (s ν - (e + 1)) := by
                        rw [hDv]
          calc mixedCoefficientProduct (fastCoefficientPower b (e + 1)) o ν
              = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm ν),
                  b ⇑p.1 *
                    (mixedCoefficientProduct (fastCoefficientPower β e) O ⇑p.2 *
                      fastMonomial X ⇑p.2 * Dv ^ (s ⇑p.2 - e)) := hL
            _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm ν),
                  β ⇑p.1 * mixedCoefficientProduct (fastCoefficientPower β e) O ⇑p.2 *
                    fastMonomial X ν * Dv ^ (s ν - (e + 1)) := Finset.sum_congr rfl hterm
            _ = (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm ν),
                  β ⇑p.1 * mixedCoefficientProduct (fastCoefficientPower β e) O ⇑p.2) *
                  fastMonomial X ν * Dv ^ (s ν - (e + 1)) := by
                rw [Finset.sum_mul, Finset.sum_mul]
            _ = mixedCoefficientProduct (fastCoefficientPower β (e + 1)) O ν *
                  fastMonomial X ν * Dv ^ (s ν - (e + 1)) := by
                rw [hR]
        · intro ν hν
          rw [hR] at hν
          obtain ⟨p, hp, hpnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
          have hpq : p.1 + p.2 = Finsupp.equivFunOnFinite.symm ν :=
            Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hidx : (⇑p.1 : MixedFastIndex S) + ⇑p.2 = ν := by
            rw [← Finsupp.coe_add, hpq]
            simp
          have h1 : β ⇑p.1 ≠ 0 := by
            intro h0
            exact hpnz (by rw [h0, zero_mul])
          have h2 : mixedCoefficientProduct (fastCoefficientPower β e) O ⇑p.2 ≠ 0 := by
            intro h0
            exact hpnz (by rw [h0, mul_zero])
          have hk1 : 1 ≤ s ⇑p.1 := hβs' _ h1
          have hk2 : e ≤ s ⇑p.2 := ihB _ h2
          have hsum : s ν = s ⇑p.1 + s ⇑p.2 := by
            rw [← hidx, hadd]
          omega
  have hin : fastCoefficientPower i r μ = fastCoefficientPower I r μ * fastMonomial X μ * Dv ^ s' μ := by
    have hs'0 : s' 0 = 0 := by
      rw [hs']
      exact fastDampingSteps_zero S true
    have hW0 : (fun ν : MixedFastIndex S => fastMonomial X ν * Dv ^ s' ν) 0 = 1 := by
      show fastMonomial X 0 * Dv ^ s' 0 = 1
      rw [hs'0, pow_zero, mul_one]
      simp [fastMonomial]
    have hW : ∀ a c : MixedFastIndex S,
        (fun ν => fastMonomial X ν * Dv ^ s' ν) (a + c) =
          (fun ν => fastMonomial X ν * Dv ^ s' ν) a *
            (fun ν => fastMonomial X ν * Dv ^ s' ν) c := by
      intro a c
      show fastMonomial X (a + c) * Dv ^ s' (a + c) =
        fastMonomial X a * Dv ^ s' a * (fastMonomial X c * Dv ^ s' c)
      rw [fastMonomial_add, hadd' a c, pow_add]
      ring
    have hser : ser i = wderiv (fun ν => fastMonomial X ν * Dv ^ s' ν) (ser I) := by
      have h1 : i = fun κ => I κ * (fastMonomial X κ * Dv ^ s' κ) := by
        funext κ
        simp only [hi]
        ring
      rw [h1]
      exact ser_mul_weight (fun ν => fastMonomial X ν * Dv ^ s' ν) I
    calc fastCoefficientPower i r μ
        = cf (ser i ^ r) μ := fastCoefficientPower_eq_cf i r μ
      _ = cf ((wderiv (fun ν => fastMonomial X ν * Dv ^ s' ν) (ser I)) ^ r) μ := by rw [hser]
      _ = cf (wderiv (fun ν => fastMonomial X ν * Dv ^ s' ν) (ser I ^ r)) μ := by
            rw [← wderiv_pow_of_mul hW0 hW]
      _ = (fun ν => fastMonomial X ν * Dv ^ s' ν) μ * cf (ser I ^ r) μ :=
            cf_wderiv (fun ν => fastMonomial X ν * Dv ^ s' ν) (ser I ^ r) μ
      _ = (fun ν => fastMonomial X ν * Dv ^ s' ν) μ * fastCoefficientPower I r μ := by
            rw [← fastCoefficientPower_eq_cf I r μ]
      _ = fastCoefficientPower I r μ * fastMonomial X μ * Dv ^ s' μ := by
            show fastMonomial X μ * Dv ^ s' μ * fastCoefficientPower I r μ =
              fastCoefficientPower I r μ * fastMonomial X μ * Dv ^ s' μ
            ring
  exact ⟨(key ell).1 μ, (key ell).2 μ, hin⟩

end Hilbert16.MixedLayers
