import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.WeightedPolynomialPower
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

private def endpointLeftWeight (S : MixedSpec) :
    Fin (S.left.count + S.right.count) → ℝ :=
  Fin.append (fun i => (S.left.intercept i : ℝ)) (fun _ => 0)

private theorem endpointLeftWeight_sum {S : MixedSpec} (mu : MixedFastIndex S) :
    (∑ i, endpointLeftWeight S i * (mu i : ℝ)) =
      (mixedChartLeftCharge S mu : ℝ) := by
  unfold endpointLeftWeight mixedChartLeftCharge mixedLeftCost
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, zero_mul]
  norm_cast
  simp

private theorem endpointLeftWeight_nonneg {S : MixedSpec} (h : S.damped = true)
    (i : Fin (S.left.count + S.right.count)) : 0 ≤ endpointLeftWeight S i := by
  cases i using Fin.addCases with
  | left j =>
      simp [endpointLeftWeight]
      exact_mod_cast le_of_lt ((S.damped_rates h).1 j).2.1
  | right j => simp [endpointLeftWeight]

private theorem endpointWeight_nonneg {S : MixedSpec} (h : S.damped = true)
    (mu : MixedFastIndex S) :
    0 ≤ ∑ i, endpointLeftWeight S i * (mu i : ℝ) :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (endpointLeftWeight_nonneg h i) (Nat.cast_nonneg _)

private theorem endpointBeta_weight_lower {S : MixedSpec} (h : S.damped = true)
    (delta : ℝ) (_hd : 0 < delta)
    (hl : ∀ i, delta ≤ (S.left.intercept i : ℝ))
    (_hr : ∀ j, delta ≤ (S.right.intercept j : ℝ)) :
    ∀ mu x, fastBeta S mu x ≠ 0 →
      delta ≤ ∑ i, endpointLeftWeight S i * (mu i : ℝ) := by
  intro mu x hbeta
  have hmu : mu ≠ 0 := by
    unfold fastBeta at hbeta
    split_ifs at hbeta with hc
    · exact hc.1
    · exact (hbeta rfl).elim
  have hbal : mixedChartImbalance S mu = 0 := by
    unfold fastBeta at hbeta
    split_ifs at hbeta with hc
    · exact hc.2
    · exact (hbeta rfl).elim
  obtain ⟨hleft, hright⟩ := S.damped_rates h
  by_cases hsome : ∃ j, mu (Fin.castAdd S.right.count j) ≠ 0
  · obtain ⟨j, hj⟩ := hsome
    have hcoord : 1 ≤ mu (Fin.castAdd S.right.count j) := Nat.one_le_iff_ne_zero.mpr hj
    have hterm : delta ≤ (S.left.intercept j : ℝ) *
        (mu (Fin.castAdd S.right.count j) : ℝ) := by
      calc
        delta ≤ (S.left.intercept j : ℝ) := hl j
        _ = (S.left.intercept j : ℝ) * 1 := by ring
        _ ≤ (S.left.intercept j : ℝ) *
            (mu (Fin.castAdd S.right.count j) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcoord)
            (by exact_mod_cast le_of_lt (hleft j).2.1)
    have hsum : (S.left.intercept j : ℝ) *
        (mu (Fin.castAdd S.right.count j) : ℝ) ≤
        ∑ i, endpointLeftWeight S i * (mu i : ℝ) := by
      calc
        _ = endpointLeftWeight S (Fin.castAdd S.right.count j) *
            (mu (Fin.castAdd S.right.count j) : ℝ) := by simp [endpointLeftWeight]
        _ ≤ ∑ i, endpointLeftWeight S i * (mu i : ℝ) :=
          Finset.single_le_sum
            (fun i _ => mul_nonneg (endpointLeftWeight_nonneg h i) (Nat.cast_nonneg _))
            (Finset.mem_univ _)
    exact hterm.trans hsum
  · have hleft0 : ∀ j, mu (Fin.castAdd S.right.count j) = 0 := by
      intro j
      by_contra hj
      exact hsome ⟨j, hj⟩
    have hleftCharge : mixedChartLeftCharge S mu = 0 := by
      simp [mixedChartLeftCharge, mixedLeftCost, hleft0]
    have hbal' : mixedChartRightCharge S mu - mixedChartLeftCharge S mu = 0 := by
      exact hbal
    have hrightCharge : mixedChartRightCharge S mu = 0 := by
      rw [hleftCharge] at hbal'
      exact sub_eq_zero.mp hbal'
    have hright0 : ∀ j, mu (Fin.natAdd S.left.count j) = 0 := by
      intro j
      by_contra hj
      have hterm : 0 < (S.right.intercept j : ℝ) *
          (mu (Fin.natAdd S.left.count j) : ℝ) :=
        mul_pos (by exact_mod_cast (hright j).2.1)
          (by exact_mod_cast Nat.pos_of_ne_zero hj)
      have hterm_le : (S.right.intercept j : ℝ) *
          (mu (Fin.natAdd S.left.count j) : ℝ) ≤
          (mixedChartRightCharge S mu : ℝ) := by
        have hrat : S.right.intercept j *
            (mu (Fin.natAdd S.left.count j) : ℚ) ≤
            ∑ k, S.right.intercept k * (mu (Fin.natAdd S.left.count k) : ℚ) :=
          Finset.single_le_sum
            (fun k _ => mul_nonneg (le_of_lt (hright k).2.1) (Nat.cast_nonneg _))
            (Finset.mem_univ j)
        exact_mod_cast hrat
      have hzero : (mixedChartRightCharge S mu : ℝ) = 0 := by exact_mod_cast hrightCharge
      rw [hzero] at hterm_le
      linarith
    have hmu0 : mu = 0 := by
      funext i
      by_cases hi : i.val < S.left.count
      · have heq : i = Fin.castAdd S.right.count ⟨i.val, hi⟩ := by ext; rfl
        rw [heq]
        exact hleft0 ⟨i.val, hi⟩
      · have heq : i = Fin.natAdd S.left.count
            ⟨i.val - S.left.count, by omega⟩ := by
          ext
          simp
          omega
        rw [heq]
        exact hright0 ⟨i.val - S.left.count, by omega⟩
    exact (hmu hmu0).elim

private theorem endpointPolynomialMulWeightSupport {d : ℕ} (w : Fin d → ℝ)
    (u v : ℝ) (p q : MvPolynomial (Fin d) ℂ)
    (hp : ∀ nu, p.coeff nu ≠ 0 → u ≤ ∑ i, w i * (nu i : ℝ))
    (hq : ∀ nu, q.coeff nu ≠ 0 → v ≤ ∑ i, w i * (nu i : ℝ))
    (mu : Fin d →₀ ℕ) (hmul : (p * q).coeff mu ≠ 0) :
    u + v ≤ ∑ i, w i * (mu i : ℝ) := by
  classical
  rw [MvPolynomial.coeff_mul] at hmul
  obtain ⟨x, hx, hterm⟩ :
      ∃ x ∈ Finset.HasAntidiagonal.antidiagonal mu,
        p.coeff x.1 * q.coeff x.2 ≠ 0 := by
    by_contra h
    have hz : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal mu,
        p.coeff x.1 * q.coeff x.2 = 0 := by
      intro x hx
      by_contra hn
      exact h ⟨x, hx, hn⟩
    exact hmul (Finset.sum_eq_zero hz)
  have hsum : x.1 + x.2 = mu := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hleft := hp x.1 (left_ne_zero_of_mul hterm)
  have hright := hq x.2 (right_ne_zero_of_mul hterm)
  calc
    u + v ≤ (∑ i, w i * (x.1 i : ℝ)) + (∑ i, w i * (x.2 i : ℝ)) :=
      add_le_add hleft hright
    _ = ∑ i, w i * (mu i : ℝ) := by
      rw [← hsum]
      simp [Finsupp.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]

private theorem endpointFastPowerWeightSupport {S : MixedSpec} (w : Fin (S.left.count + S.right.count) → ℝ)
    (delta : ℝ) (f : MixedFastIndex S → ℂ)
    (hf : ∀ nu, f nu ≠ 0 → delta ≤ ∑ i, w i * (nu i : ℝ)) :
    ∀ ell mu, fastCoefficientPower f ell mu ≠ 0 →
      (ell : ℝ) * delta ≤ ∑ i, w i * (mu i : ℝ) := by
  intro ell mu hcoeff
  let N := additiveFastDegree mu
  have hp : ∀ nu, (finiteFastPolynomial N f).coeff nu ≠ 0 →
      delta ≤ ∑ i, w i * (nu i : ℝ) := by
    intro nu hnu
    rw [finiteFastPolynomial_coeff] at hnu
    split_ifs at hnu with hN
    · apply hf
      exact hnu
    · exact (hnu rfl).elim
  have hpow := polynomial_pow_weight_support w delta (finiteFastPolynomial N f) hp ell
    (Finsupp.equivFunOnFinite.symm mu) (by simpa [fastCoefficientPower, N] using hcoeff)
  have hcoord : ∀ i, (Finsupp.equivFunOnFinite.symm mu) i = mu i := by
    intro i
    rfl
  simpa only [N, hcoord] using hpow

private theorem endpointCoefficientProductWeightSupport {d : ℕ} (w : Fin d → ℝ)
    (u v : ℝ) (f g : (Fin d → ℕ) → ℂ)
    (hf : ∀ nu, f nu ≠ 0 → u ≤ ∑ i, w i * (nu i : ℝ))
    (hg : ∀ nu, g nu ≠ 0 → v ≤ ∑ i, w i * (nu i : ℝ)) :
    ∀ mu, mixedCoefficientProduct f g mu ≠ 0 →
      u + v ≤ ∑ i, w i * (mu i : ℝ) := by
  intro mu hcoeff
  let N := additiveFastDegree mu
  have hp : ∀ nu, (finiteFastPolynomial N f).coeff nu ≠ 0 →
      u ≤ ∑ i, w i * (nu i : ℝ) := by
    intro nu hnu
    rw [finiteFastPolynomial_coeff] at hnu
    split_ifs at hnu with hN
    · apply hf
      exact hnu
    · exact (hnu rfl).elim
  have hq : ∀ nu, (finiteFastPolynomial N g).coeff nu ≠ 0 →
      v ≤ ∑ i, w i * (nu i : ℝ) := by
    intro nu hnu
    rw [finiteFastPolynomial_coeff] at hnu
    split_ifs at hnu with hN
    · apply hg
      exact hnu
    · exact (hnu rfl).elim
  have hprod := endpointPolynomialMulWeightSupport w u v
    (finiteFastPolynomial N f) (finiteFastPolynomial N g) hp hq
    (Finsupp.equivFunOnFinite.symm mu)
    (by simpa [mixedCoefficientProduct, N] using hcoeff)
  have hcoord : ∀ i, (Finsupp.equivFunOnFinite.symm mu) i = mu i := by
    intro i
    rfl
  simpa only [N, hcoord] using hprod

/- Proof sketch. Weight each left slot by its intercept and each right slot by zero. A nonzero balanced
beta has a nonzero left index, so its weight is at least delta. The polynomial coefficient formulas propagate
this bound through the balanced power and its product with the output fiber; every output index has
nonnegative left weight. The input charge is nonnegative. At degree zero the endpoint factor vanishes unless
ell and the input index are zero, which contradicts the strict charge bound. -/
/-- The balanced exponential degree cannot exceed the endpoint charge budget.
Source: `08-mixed.tex:921–925,1011–1022`. -/
theorem fastEndpointFactor_eq_zero_of_charge {S : MixedSpec} (h : S.damped = true)
    (delta : ℝ) (hd : 0 < delta)
    (hl : ∀ i, delta ≤ (S.left.intercept i : ℝ)) (hr : ∀ j, delta ≤ (S.right.intercept j : ℝ))
    (degree ell : ℕ) (muout muin : MixedFastIndex S)
    (hcharge : ((mixedChartLeftCharge S muout + mixedChartRightCharge S muin : ℚ) : ℝ) < delta * ell) :
    ∀ eta v c, fastEndpointFactor S degree ell muout muin eta v c = 0 := by
  intro eta v c
  have hrightNonneg : 0 ≤ (mixedChartRightCharge S muin : ℝ) := by
    obtain ⟨_, hrightRates⟩ := S.damped_rates h
    have hterms : 0 ≤ ∑ j,
        (S.right.intercept j : ℝ) * (muin (Fin.natAdd S.left.count j) : ℝ) :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (by exact_mod_cast le_of_lt (hrightRates j).2.1) (Nat.cast_nonneg _)
    have heq : (mixedChartRightCharge S muin : ℝ) = ∑ j,
        (S.right.intercept j : ℝ) * (muin (Fin.natAdd S.left.count j) : ℝ) := by
      simp [mixedChartRightCharge, mixedRightCost]
    rw [heq]
    exact hterms
  by_cases hm : degree = 0
  · subst degree
    by_cases hzero : ell = 0 ∧ muin = 0
    · have hleftNonneg : 0 ≤ (mixedChartLeftCharge S muout : ℝ) := by
        rw [← endpointLeftWeight_sum]
        exact endpointWeight_nonneg h muout
      have hsum : 0 ≤
          ((mixedChartLeftCharge S muout + mixedChartRightCharge S muin : ℚ) : ℝ) := by
        simpa only [Rat.cast_add] using add_nonneg hleftNonneg hrightNonneg
      have hneg :
          ((mixedChartLeftCharge S muout + mixedChartRightCharge S muin : ℚ) : ℝ) < 0 := by
        simpa [hzero.1] using hcharge
      linarith
    · simp [fastEndpointFactor, hzero]
  ·
    by_contra hfactor
    have hfactor' : fastEndpointFactor S degree ell muout muin eta v c ≠ 0 := hfactor
    simp only [fastEndpointFactor, if_neg hm] at hfactor'
    have hprod : mixedCoefficientProduct
        (fastCoefficientPower (fun nu => fastBeta S nu (c, 0, eta)) ell)
        (fun nu => mixedDetuningSubstitution S (fastFiber S degree) (fastBeta S) (c, 0, eta) nu)
        muout ≠ 0 := by
      by_contra hz
      simp [hz] at hfactor'
    have hbeta : ∀ nu, fastBeta S nu (c, 0, eta) ≠ 0 →
        delta ≤ ∑ i, endpointLeftWeight S i * (nu i : ℝ) := by
      intro nu hn
      exact endpointBeta_weight_lower h delta hd hl hr nu (c, 0, eta) hn
    have hpower : ∀ nu, fastCoefficientPower (fun ν => fastBeta S ν (c, 0, eta)) ell nu ≠ 0 →
        (ell : ℝ) * delta ≤ ∑ i, endpointLeftWeight S i * (nu i : ℝ) :=
      endpointFastPowerWeightSupport (endpointLeftWeight S) delta
        (fun ν => fastBeta S ν (c, 0, eta)) hbeta ell
    have hfiber : ∀ nu,
        mixedDetuningSubstitution S (fastFiber S degree) (fastBeta S) (c, 0, eta) nu ≠ 0 →
          0 ≤ ∑ i, endpointLeftWeight S i * (nu i : ℝ) := by
      intro nu _
      exact endpointWeight_nonneg h nu
    have hbound := endpointCoefficientProductWeightSupport (endpointLeftWeight S)
      ((ell : ℝ) * delta) 0
      (fastCoefficientPower (fun ν => fastBeta S ν (c, 0, eta)) ell)
      (fun ν => mixedDetuningSubstitution S (fastFiber S degree) (fastBeta S) (c, 0, eta) ν)
      hpower hfiber muout hprod
    rw [endpointLeftWeight_sum] at hbound
    have hcharge' :
        ((mixedChartLeftCharge S muout + mixedChartRightCharge S muin : ℚ) : ℝ) <
          delta * (ell : ℝ) := by
      simpa [mul_comm] using hcharge
    have : delta * (ell : ℝ) ≤
        ((mixedChartLeftCharge S muout + mixedChartRightCharge S muin : ℚ) : ℝ) := by
      have hbound' : delta * (ell : ℝ) ≤ (mixedChartLeftCharge S muout : ℝ) := by
        nlinarith [hbound]
      have hsumle : (mixedChartLeftCharge S muout : ℝ) ≤
          ((mixedChartLeftCharge S muout + mixedChartRightCharge S muin : ℚ) : ℝ) := by
        simpa only [Rat.cast_add] using le_add_of_nonneg_right hrightNonneg
      exact le_trans hbound' hsumle
    linarith

end Hilbert16.MixedLayers
