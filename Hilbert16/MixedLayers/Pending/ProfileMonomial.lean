import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ForestCosts
/-!
# Amplitude monomials of the mixed profiles
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private lemma mixedRate_mul_clock (R : MixedRateList) {L W : ℝ} (hL : L ≠ 0)
    (j : Fin R.count) :
    R.rate (W / L) j * L = (R.intercept j : ℝ) * L + (R.slope j : ℝ) * W := by
  unfold MixedRateList.rate
  field_simp [hL]

private lemma mixedRate_monomial_sum (R : MixedRateList) {L : ℝ} (hL : L ≠ 0)
    (W t : ℝ) (ν : Fin R.count → ℕ) :
    (∑ j, (ν j : ℝ) * (-R.rate (W / L) j * L * t)) =
      -(((∑ j, (R.intercept j : ℝ) * (ν j : ℝ)) * L +
          (∑ j, (R.slope j : ℝ) * (ν j : ℝ)) * W) * t) := by
  classical
  calc
    _ = ∑ j, (-(((R.intercept j : ℝ) * L + (R.slope j : ℝ) * W) *
          (ν j : ℝ))) * t := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [show -R.rate (W / L) j * L = -(R.rate (W / L) j * L) by ring,
        mixedRate_mul_clock R hL j]
      ring
    _ = (∑ j, -(((R.intercept j : ℝ) * L + (R.slope j : ℝ) * W) *
          (ν j : ℝ))) * t := by rw [Finset.sum_mul]
    _ = -((∑ j, ((R.intercept j : ℝ) * L + (R.slope j : ℝ) * W) *
          (ν j : ℝ))) * t := by rw [Finset.sum_neg_distrib]
    _ = -(((∑ j, (R.intercept j : ℝ) * (ν j : ℝ)) * L +
          (∑ j, (R.slope j : ℝ) * (ν j : ℝ)) * W) * t) := by
      have hs :
          (∑ j, ((R.intercept j : ℝ) * L + (R.slope j : ℝ) * W) * (ν j : ℝ)) =
            (∑ j, (R.intercept j : ℝ) * (ν j : ℝ)) * L +
              (∑ j, (R.slope j : ℝ) * (ν j : ℝ)) * W := by
        calc
          _ = ∑ j, ((R.intercept j : ℝ) * L * (ν j : ℝ) +
              (R.slope j : ℝ) * W * (ν j : ℝ)) := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _ = _ := by
            rw [Finset.sum_add_distrib]
            congr 1
            · calc
                _ = ∑ j, ((R.intercept j : ℝ) * (ν j : ℝ)) * L := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
                _ = _ := by rw [← Finset.sum_mul]
            · calc
                _ = ∑ j, ((R.slope j : ℝ) * (ν j : ℝ)) * W := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
                _ = _ := by rw [← Finset.sum_mul]
      rw [hs]
      ring

private lemma mixedLeftAction_sum (S : MixedSpec) (L W : ℝ) (μ : MixedFastIndex S) :
    mixedLeftAction S L W μ =
      (∑ j, (S.left.intercept j : ℝ) * (μ (Fin.castAdd S.right.count j) : ℝ)) * L +
        (∑ j, (S.left.slope j : ℝ) * (μ (Fin.castAdd S.right.count j) : ℝ)) * W := by
  simp [mixedLeftAction, mixedLeftCost, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]

private lemma mixedRightAction_sum (S : MixedSpec) (L W : ℝ) (μ : MixedFastIndex S) :
    mixedRightAction S L W μ =
      (∑ j, (S.right.intercept j : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ)) * L +
        (∑ j, (S.right.slope j : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ)) * W := by
  simp [mixedRightAction, mixedRightCost, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]

/- Proof sketch. Unfold `fastMonomial`, `mixedProfiles`, `complexify`, `mixedLeftAction`,
`mixedRightAction`, `mixedLeftCost`, `mixedRightCost`, `MixedRateList.rate`. Split the product
over `Fin (l + r)` by `Fin.prod_univ_add` and use `Fin.append_left`/`Fin.append_right`; each
factor is `(e_i * exp (-rate_i L s))^{μ_i} = e_i^{μ_i} * exp (-(μ_i * rate_i L s))`
(`mul_pow`, `← Complex.exp_nat_mul`, `Complex.ofReal_exp`), and
`rate_i(W/L) * L = intercept_i * L + slope_i * W` since `L ≠ 0`. Collect the exponentials
(`Finset.prod_mul_distrib`, `← Complex.exp_sum`) and compare exponents
(`Finset.sum_mul`, `push_cast`, `field_simp`, `ring`). -/
/-- The amplitude monomial of the profiles at time `s` is the amplitude monomial times
the exponential of the left and right actions. -/
theorem fastMonomial_mixedProfiles (S : MixedSpec) {L : ℝ} (hL : L ≠ 0) (W s : ℝ)
    (e : Space S.left.count) (d : Space S.right.count) (μ : MixedFastIndex S) :
    fastMonomial (Fin.append (complexify (mixedProfiles S.left L W s e))
        (complexify (mixedProfiles S.right L W (1 - s) d))) μ =
      fastMonomial (Fin.append (complexify e) (complexify d)) μ *
        (Real.exp (-(mixedLeftAction S L W μ * s + mixedRightAction S L W μ * (1 - s))) : ℂ) := by
  classical
  simp only [fastMonomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    mixedProfiles, complexify, Complex.ofReal_mul, Complex.ofReal_exp,
    mul_pow, ← Complex.exp_nat_mul, Finset.prod_mul_distrib, ← Complex.exp_sum]
  have hleft :
      (∑ j : Fin S.left.count,
        (μ (Fin.castAdd S.right.count j) : ℂ) *
          (((-S.left.rate (W / L) j : ℝ) : ℂ) * (L : ℂ) * (s : ℂ))) =
        -((mixedLeftAction S L W μ * s : ℝ) : ℂ) := by
    rw [mixedLeftAction_sum]
    exact_mod_cast mixedRate_monomial_sum S.left hL W s
      (fun j => μ (Fin.castAdd S.right.count j))
  have hright :
      (∑ j : Fin S.right.count,
        (μ (Fin.natAdd S.left.count j) : ℂ) *
          (((-S.right.rate (W / L) j : ℝ) : ℂ) * (L : ℂ) * ((1 - s : ℝ) : ℂ))) =
        -((mixedRightAction S L W μ * (1 - s) : ℝ) : ℂ) := by
    rw [mixedRightAction_sum]
    exact_mod_cast mixedRate_monomial_sum S.right hL W (1 - s)
      (fun j => μ (Fin.natAdd S.left.count j))
  rw [hleft, hright]
  have harg :
      -((mixedLeftAction S L W μ * s : ℝ) : ℂ) +
          -((mixedRightAction S L W μ * (1 - s) : ℝ) : ℂ) =
        ((-(mixedLeftAction S L W μ * s +
          mixedRightAction S L W μ * (1 - s)) : ℝ) : ℂ) := by
    push_cast
    ring
  calc
    _ = ((∏ x, (e x : ℂ) ^ μ (Fin.castAdd S.right.count x)) *
        (∏ x, (d x : ℂ) ^ μ (Fin.natAdd S.left.count x))) *
          (Complex.exp (-((mixedLeftAction S L W μ * s : ℝ) : ℂ)) *
            Complex.exp (-((mixedRightAction S L W μ * (1 - s) : ℝ) : ℂ))) := by ring
    _ = _ := by rw [← Complex.exp_add]
    _ = _ := by rw [harg]

end Hilbert16.MixedLayers
