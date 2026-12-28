import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastBaseUniformBound
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
/-!
# The stage-true value as a graded sum of endpoint terms

The truncated endpoint value of a charge is the absolutely convergent sum over endpoint pairs and balanced degrees of
its truncated inverse-ratio polynomials, and with Gevrey-1 coefficients, geometrically dominated truncations and
amplitudes at three quarters of the majorant radius, its part of endpoint degree at least `J` costs `(3/4)^J`.
Source: `08-mixed.tex:755–766,1073–1137,1166–1183`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. As in `fastBaseValueAt_true_uniform_bound` (FastBaseUniformBound.lean). Write `deg z :=
additiveFastDegree z.1.1 + additiveFastDegree z.1.2`, `G z := maj z.1 z.2 * ra ^ deg z * R ^ z.2`, `Sm := ∑' G`. Each
inner term `iteratedDeriv i … / i! * X^{μ.1+μ.2} * Dv^… * LDv^ell` has norm `≤ rate^i i! * G z * (3/4)^{deg z}`
(`hbd`, `norm_fastMonomial_le_of_le` with `‖X i‖ ≤ ‖X‖ ≤ (3/4) ra`, `‖Dv^…‖ ≤ 1`, `‖LDv^ell‖ ≤ R^ell`). Since
`i! ≤ Q^i` for `i < Q` and `Q rate ‖h‖ ≤ 1/2`, `‖τ z‖ ≤ ∑_{i<Q} (1/2)^i G z (3/4)^{deg z} ≤ 2 G z (3/4)^{deg z}`
(`sum_geometric_two_le`). Hence `‖τ‖` is summable (`Summable.of_nonneg_of_le`), and
`∑' z, (if J ≤ deg z then ‖τ z‖ else 0) ≤ 2 (3/4)^J Sm` (`(3/4)^{deg z} ≤ (3/4)^J` on the support, `tsum_le_tsum`).
Value: unfold `fastFullChargeTerm`; for each `i` the iterated sum `∑' μ, ∑' ell` equals the sum over the product
(`Summable.tsum_prod'` with the summable bound, as in `norm_tsum_tsum_le_of_bound`), the finite sum over `i` commutes with
`tsum` (`Summable.tsum_finsetSum` / `hasSum_sum`), and the prefix factors out (`HasSum.mul_left`). -/
/-- The truncated endpoint value is the sum of its graded endpoint terms, with the part of degree at least `J` bounded by
`2 (3/4)^J` times the majorant sum. -/
theorem fastFullChargeTerm_graded {S : MixedSpec} (m Q : ℕ) (Dv LDv q h : ℂ) (pt : MixedCoefficientPoint S)
    {rate R ra : ℝ} (maj : (MixedFastIndex S × MixedFastIndex S) → ℕ → ℝ)
    (hrate : 0 < rate) (hR : 1 ≤ R) (hra : 0 ≤ ra) (hmaj0 : ∀ μ ell, 0 ≤ maj μ ell)
    (hsum : Summable fun z : (MixedFastIndex S × MixedFastIndex S) × ℕ =>
      maj z.1 z.2 * ra ^ (additiveFastDegree z.1.1 + additiveFastDegree z.1.2) * R ^ z.2)
    (hbd : ∀ (ell i : ℕ) (μ : MixedFastIndex S × MixedFastIndex S),
      ‖iteratedDeriv i (fastInfinityExtension (fastEndpointFactor S m ell μ.1 μ.2 pt.2.2.2 pt.2.2.1)) 0 /
          (i.factorial : ℂ)‖ ≤ rate ^ i * (i.factorial : ℝ) * maj μ ell)
    (hamp : ‖fastAmplitudes pt‖ ≤ 3 / 4 * ra) (hDv : ‖Dv‖ ≤ 1) (hLD : ‖LDv‖ ≤ R) (hq : ‖q‖ ≤ 1)
    (hgev : (Q : ℝ) * rate * ‖h‖ ≤ 1 / 2) :
    Summable (fun z : (MixedFastIndex S × MixedFastIndex S) × ℕ =>
      ‖(if m = 0 then (1 : ℂ) else q) * ∑ i ∈ Finset.range Q, h ^ i *
        (iteratedDeriv i (fastInfinityExtension (fastEndpointFactor S m z.2 z.1.1 z.1.2 pt.2.2.2 pt.2.2.1)) 0 /
            (i.factorial : ℂ) * fastMonomial (fastAmplitudes pt) (fun t => z.1.1 t + z.1.2 t) *
          Dv ^ (fastPairSteps S z.1 - z.2) * LDv ^ z.2)‖) ∧
    HasSum (fun z : (MixedFastIndex S × MixedFastIndex S) × ℕ =>
      (if m = 0 then (1 : ℂ) else q) * ∑ i ∈ Finset.range Q, h ^ i *
        (iteratedDeriv i (fastInfinityExtension (fastEndpointFactor S m z.2 z.1.1 z.1.2 pt.2.2.2 pt.2.2.1)) 0 /
            (i.factorial : ℂ) * fastMonomial (fastAmplitudes pt) (fun t => z.1.1 t + z.1.2 t) *
          Dv ^ (fastPairSteps S z.1 - z.2) * LDv ^ z.2))
      (fastFullChargeTerm S Q m Dv LDv q h pt) ∧
    ∀ J : ℕ, (∑' z : (MixedFastIndex S × MixedFastIndex S) × ℕ,
      if J ≤ additiveFastDegree z.1.1 + additiveFastDegree z.1.2 then
        ‖(if m = 0 then (1 : ℂ) else q) * ∑ i ∈ Finset.range Q, h ^ i *
          (iteratedDeriv i (fastInfinityExtension (fastEndpointFactor S m z.2 z.1.1 z.1.2 pt.2.2.2 pt.2.2.1)) 0 /
              (i.factorial : ℂ) * fastMonomial (fastAmplitudes pt) (fun t => z.1.1 t + z.1.2 t) *
            Dv ^ (fastPairSteps S z.1 - z.2) * LDv ^ z.2)‖
      else 0) ≤
      2 * (∑' z : (MixedFastIndex S × MixedFastIndex S) × ℕ,
        maj z.1 z.2 * ra ^ (additiveFastDegree z.1.1 + additiveFastDegree z.1.2) * R ^ z.2) * (3 / 4) ^ J := by
  classical
  let deg : (MixedFastIndex S × MixedFastIndex S) × ℕ → ℕ := fun z =>
    additiveFastDegree z.1.1 + additiveFastDegree z.1.2
  let G : (MixedFastIndex S × MixedFastIndex S) × ℕ → ℝ := fun z =>
    maj z.1 z.2 * ra ^ deg z * R ^ z.2
  let c : ℂ := if m = 0 then 1 else q
  let term (i : ℕ) (z : (MixedFastIndex S × MixedFastIndex S) × ℕ) : ℂ :=
    (iteratedDeriv i (fastInfinityExtension
        (fastEndpointFactor S m z.2 z.1.1 z.1.2 pt.2.2.2 pt.2.2.1)) 0 / (i.factorial : ℂ)) *
      fastMonomial (fastAmplitudes pt) (fun t => z.1.1 t + z.1.2 t) *
      Dv ^ (fastPairSteps S z.1 - z.2) * LDv ^ z.2
  let W (z : (MixedFastIndex S × MixedFastIndex S) × ℕ) : ℂ :=
    c * ∑ i ∈ Finset.range Q, h ^ i * term i z

  have hG0 : ∀ z, 0 ≤ G z := by
    intro z
    have hm := hmaj0 z.1 z.2
    dsimp [G]
    positivity
  have hmono : ∀ μ : MixedFastIndex S × MixedFastIndex S,
      ‖fastMonomial (fastAmplitudes pt) (fun t => μ.1 t + μ.2 t)‖ ≤
        (3 / 4 : ℝ) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) *
          ra ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) := by
    intro μ
    have h1 := norm_fastMonomial_le_of_le (fastAmplitudes pt) (fun t => μ.1 t + μ.2 t)
      (A := (3 / 4 : ℝ) * ra) (fun t => (norm_le_pi_norm _ t).trans hamp)
    have hdeg : additiveFastDegree (fun t => μ.1 t + μ.2 t) =
        additiveFastDegree μ.1 + additiveFastDegree μ.2 := by
      simp [additiveFastDegree, Finset.sum_add_distrib]
    rw [hdeg] at h1
    calc
      _ ≤ ((3 / 4 : ℝ) * ra) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) := h1
      _ = (3 / 4 : ℝ) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) *
          ra ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) := by rw [mul_pow]

  have hpowDv : ∀ z : (MixedFastIndex S × MixedFastIndex S) × ℕ,
      ‖Dv ^ (fastPairSteps S z.1 - z.2)‖ ≤ 1 := by
    intro z
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hDv
  have hpowLD : ∀ z : (MixedFastIndex S × MixedFastIndex S) × ℕ,
      ‖LDv ^ z.2‖ ≤ R ^ z.2 := by
    intro z
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hLD _

  have hterm : ∀ i z, ‖term i z‖ ≤
      rate ^ i * (i.factorial : ℝ) * G z * (3 / 4 : ℝ) ^ deg z := by
    intro i z
    have hc := hbd z.2 i z.1
    have hm := hmaj0 z.1 z.2
    have hA0 : 0 ≤ rate ^ i * (i.factorial : ℝ) * maj z.1 z.2 := by positivity
    have hmono' : ‖fastMonomial (fastAmplitudes pt) (fun t => z.1.1 t + z.1.2 t)‖ ≤
        (3 / 4 : ℝ) ^ deg z * ra ^ deg z := by
      simpa [deg] using hmono z.1
    rw [norm_mul, norm_mul, norm_mul]
    calc
      _ ≤ (rate ^ i * (i.factorial : ℝ) * maj z.1 z.2) *
          ‖fastMonomial (fastAmplitudes pt) (fun t => z.1.1 t + z.1.2 t)‖ *
            ‖Dv ^ (fastPairSteps S z.1 - z.2)‖ * ‖LDv ^ z.2‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (rate ^ i * (i.factorial : ℝ) * maj z.1 z.2) *
          ((3 / 4 : ℝ) ^ deg z * ra ^ deg z) *
            ‖Dv ^ (fastPairSteps S z.1 - z.2)‖ * ‖LDv ^ z.2‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmono' hA0) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (rate ^ i * (i.factorial : ℝ) * maj z.1 z.2) *
          ((3 / 4 : ℝ) ^ deg z * ra ^ deg z) * 1 * ‖LDv ^ z.2‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpowDv z) (by positivity)) (norm_nonneg _)
      _ ≤ (rate ^ i * (i.factorial : ℝ) * maj z.1 z.2) *
          ((3 / 4 : ℝ) ^ deg z * ra ^ deg z) * 1 * R ^ z.2 := by
        exact mul_le_mul_of_nonneg_left (hpowLD z) (by positivity)
      _ = rate ^ i * (i.factorial : ℝ) * G z * (3 / 4 : ℝ) ^ deg z := by
        dsimp [G]
        ring

  have hweight : ∀ z, (3 / 4 : ℝ) ^ deg z ≤ 1 := by
    intro z
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hterm_summable : ∀ i, Summable (fun z => term i z) := by
    intro i
    have hbound : ∀ z, ‖term i z‖ ≤ (rate ^ i * (i.factorial : ℝ)) * G z := by
      intro z
      calc
        ‖term i z‖ ≤ rate ^ i * (i.factorial : ℝ) * G z * (3 / 4 : ℝ) ^ deg z := hterm i z
        _ ≤ rate ^ i * (i.factorial : ℝ) * G z := by
          exact mul_le_of_le_one_right
            (mul_nonneg (by positivity) (hG0 z)) (hweight z)
    have hnorm : Summable (fun z => ‖term i z‖) :=
      Summable.of_nonneg_of_le (fun z => norm_nonneg _) hbound
        (hsum.mul_left (rate ^ i * (i.factorial : ℝ)))
    exact hnorm.of_norm

  have hfac : ∀ i, i < Q → (i.factorial : ℝ) ≤ (Q : ℝ) ^ i := by
    intro i hi
    have h1 : i.factorial ≤ i ^ i := Nat.factorial_le_pow i
    have h2 : i ^ i ≤ Q ^ i := Nat.pow_le_pow_left hi.le i
    exact_mod_cast h1.trans h2
  have hgeo : ∀ i ∈ Finset.range Q,
      ‖h‖ ^ i * rate ^ i * (i.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ i := by
    intro i hi
    have hiQ : i < Q := Finset.mem_range.mp hi
    have hbase : ‖h‖ * rate * (Q : ℝ) ≤ 1 / 2 := by
      calc
        ‖h‖ * rate * (Q : ℝ) = (Q : ℝ) * rate * ‖h‖ := by ring
        _ ≤ 1 / 2 := hgev
    calc
      ‖h‖ ^ i * rate ^ i * (i.factorial : ℝ) ≤
          ‖h‖ ^ i * rate ^ i * (Q : ℝ) ^ i := by
            gcongr
            exact hfac i hiQ
      _ = (‖h‖ * rate * (Q : ℝ)) ^ i := by ring
      _ ≤ (1 / 2 : ℝ) ^ i := by
        exact pow_le_pow_left₀ (by positivity) hbase i

  have hpref : ‖c‖ ≤ 1 := by
    dsimp [c]
    split_ifs with hm
    · simp
    · exact hq

  have hWbound : ∀ z, ‖W z‖ ≤ 2 * G z * (3 / 4 : ℝ) ^ deg z := by
    intro z
    have hterm' : ∀ i ∈ Finset.range Q,
        ‖h ^ i * term i z‖ ≤ (1 / 2 : ℝ) ^ i * (G z * (3 / 4 : ℝ) ^ deg z) := by
      intro i hi
      rw [norm_mul, norm_pow]
      calc
        ‖h‖ ^ i * ‖term i z‖ ≤
            ‖h‖ ^ i * (rate ^ i * (i.factorial : ℝ) * G z * (3 / 4 : ℝ) ^ deg z) :=
              mul_le_mul_of_nonneg_left (hterm i z) (by positivity)
        _ = (‖h‖ ^ i * rate ^ i * (i.factorial : ℝ)) *
            (G z * (3 / 4 : ℝ) ^ deg z) := by ring
        _ ≤ (1 / 2 : ℝ) ^ i * (G z * (3 / 4 : ℝ) ^ deg z) :=
          mul_le_mul_of_nonneg_right (hgeo i hi)
            (mul_nonneg (hG0 z) (by positivity))
    have hsum_bound : ‖∑ i ∈ Finset.range Q, h ^ i * term i z‖ ≤
        (∑ i ∈ Finset.range Q, (1 / 2 : ℝ) ^ i) *
          (G z * (3 / 4 : ℝ) ^ deg z) := by
      calc
        _ ≤ ∑ i ∈ Finset.range Q, ‖h ^ i * term i z‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range Q,
              ((1 / 2 : ℝ) ^ i * (G z * (3 / 4 : ℝ) ^ deg z)) := by
                exact Finset.sum_le_sum fun i hi => hterm' i hi
        _ = (∑ i ∈ Finset.range Q, (1 / 2 : ℝ) ^ i) *
              (G z * (3 / 4 : ℝ) ^ deg z) := by rw [Finset.sum_mul]
    have hgeom' : (∑ i ∈ Finset.range Q, (1 / 2 : ℝ) ^ i) ≤ 2 := sum_geometric_two_le Q
    dsimp [W]
    rw [norm_mul]
    calc
      ‖c‖ * ‖∑ i ∈ Finset.range Q, h ^ i * term i z‖ ≤
          1 * ‖∑ i ∈ Finset.range Q, h ^ i * term i z‖ :=
            mul_le_mul_of_nonneg_right hpref (norm_nonneg _)
      _ = ‖∑ i ∈ Finset.range Q, h ^ i * term i z‖ := one_mul _
      _ ≤ (∑ i ∈ Finset.range Q, (1 / 2 : ℝ) ^ i) *
            (G z * (3 / 4 : ℝ) ^ deg z) := hsum_bound
      _ ≤ 2 * (G z * (3 / 4 : ℝ) ^ deg z) :=
            mul_le_mul_of_nonneg_right hgeom'
              (mul_nonneg (hG0 z) (by positivity))
      _ = 2 * G z * (3 / 4 : ℝ) ^ deg z := by ring

  have hnormW : Summable (fun z => ‖W z‖) :=
    Summable.of_nonneg_of_le (fun z => norm_nonneg _) (fun z => by
      calc
        ‖W z‖ ≤ 2 * G z * (3 / 4 : ℝ) ^ deg z := hWbound z
        _ ≤ 2 * G z :=
          mul_le_of_le_one_right (mul_nonneg (by norm_num) (hG0 z)) (hweight z))
      (hsum.mul_left 2)

  have hseries : ∀ i, Summable (fun z => h ^ i * term i z) := by
    intro i
    exact (hterm_summable i).mul_left (h ^ i)
  have hsumW : Summable (fun z => ∑ i ∈ Finset.range Q, h ^ i * term i z) := by
    exact summable_sum fun i hi => hseries i
  have hsumW' : Summable W := by
    have h := hsumW.mul_left c
    simpa [W] using h
  have hsum_exchange : (∑' z, ∑ i ∈ Finset.range Q, h ^ i * term i z) =
      ∑ i ∈ Finset.range Q, h ^ i * (∑' z, term i z) := by
    rw [Summable.tsum_finsetSum (fun i hi => (hterm_summable i).mul_left (h ^ i))]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [tsum_mul_left]
  have hprod : ∀ i,
      (∑' z : (MixedFastIndex S × MixedFastIndex S) × ℕ, term i z) =
        ∑' μ : MixedFastIndex S × MixedFastIndex S, ∑' ell : ℕ, term i (μ, ell) := by
    intro i
    have hrow : ∀ μ : MixedFastIndex S × MixedFastIndex S,
        Summable (fun ell : ℕ => term i (μ, ell)) := fun μ => (hterm_summable i).prod_factor μ
    exact (hterm_summable i).tsum_prod' hrow
  have hsum_eq : (∑' z, W z) = fastFullChargeTerm S Q m Dv LDv q h pt := by
    change (∑' z, c * ∑ i ∈ Finset.range Q, h ^ i * term i z) =
      c * ∑ i ∈ Finset.range Q, h ^ i * (∑' μ, ∑' ell, term i (μ, ell))
    rw [tsum_mul_left, hsum_exchange]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [hprod i]
  have hvalue : HasSum W (fastFullChargeTerm S Q m Dv LDv q h pt) := by
    have hw := hsumW'.hasSum
    rw [hsum_eq] at hw
    exact hw

  have htail : ∀ J : ℕ,
      (∑' z : (MixedFastIndex S × MixedFastIndex S) × ℕ,
        if J ≤ deg z then ‖W z‖ else 0) ≤
        2 * (∑' z : (MixedFastIndex S × MixedFastIndex S) × ℕ, G z) * (3 / 4 : ℝ) ^ J := by
    intro J
    have htail_summable : Summable (fun z : (MixedFastIndex S × MixedFastIndex S) × ℕ =>
        if J ≤ deg z then ‖W z‖ else 0) :=
      Summable.of_nonneg_of_le (fun z => by split_ifs <;> positivity)
        (fun z => by
          split_ifs
          · exact le_rfl
          · exact norm_nonneg _) hnormW
    have hpoint : ∀ z, (if J ≤ deg z then ‖W z‖ else 0) ≤
        2 * (3 / 4 : ℝ) ^ J * G z := by
      intro z
      split_ifs with hz
      · calc
          ‖W z‖ ≤ 2 * G z * (3 / 4 : ℝ) ^ deg z := hWbound z
          _ ≤ 2 * G z * (3 / 4 : ℝ) ^ J := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hz)
              (mul_nonneg (by norm_num) (hG0 z))
          _ = 2 * (3 / 4 : ℝ) ^ J * G z := by ring
      · exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (hG0 z)
    calc
      _ ≤ ∑' z, 2 * (3 / 4 : ℝ) ^ J * G z :=
        Summable.tsum_le_tsum hpoint htail_summable (hsum.mul_left _)
      _ = 2 * (3 / 4 : ℝ) ^ J * (∑' z, G z) := tsum_mul_left
      _ = 2 * (∑' z, G z) * (3 / 4 : ℝ) ^ J := by ring

  have hWdef : ∀ z, W z =
      (if m = 0 then (1 : ℂ) else q) * ∑ i ∈ Finset.range Q, h ^ i *
        ((iteratedDeriv i (fastInfinityExtension
          (fastEndpointFactor S m z.2 z.1.1 z.1.2 pt.2.2.2 pt.2.2.1)) 0 /
            (i.factorial : ℂ)) * fastMonomial (fastAmplitudes pt)
          (fun t => z.1.1 t + z.1.2 t) * Dv ^ (fastPairSteps S z.1 - z.2) * LDv ^ z.2) := by
    intro z
    rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hWdef] using hnormW
  · simpa only [hWdef] using hvalue
  · intro J
    simpa only [deg, G, hWdef] using htail J

end Hilbert16.MixedLayers
