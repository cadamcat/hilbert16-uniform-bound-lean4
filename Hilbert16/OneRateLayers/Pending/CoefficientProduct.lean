import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.OneRateLayers.CoefficientBasics
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.PolynomialCoefficient
import Hilbert16.OneRateLayers.Pending.TaylorRemainder
import Hilbert16.OneRateLayers.Pending.WeightedVanishing
/-!
# Taylor coefficients of products
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Asymptotics Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private theorem analyticOnNhd_eval_mvPolynomial {m : ℕ} (P : MvPolynomial (Fin m) ℂ) :
    AnalyticOnNhd ℂ (fun X : ComplexSpace m => MvPolynomial.eval X P) Set.univ := by
  intro X _
  induction P using MvPolynomial.induction_on with
  | C c =>
      simpa only [MvPolynomial.eval_C] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexSpace m => c) X)
  | add p q hp hq =>
      exact (hp.add hq).congr (Filter.Eventually.of_forall fun y => by
        simp only [MvPolynomial.eval_add]
        rfl)
  | mul_X p i hp =>
      have hi : AnalyticAt ℂ (fun y : ComplexSpace m => y i) X :=
        ((ContinuousLinearMap.proj i : ComplexSpace m →L[ℂ] ℂ).analyticAt X).congr
          (Filter.Eventually.of_forall fun y => rfl)
      exact (hp.mul hi).congr (Filter.Eventually.of_forall fun y => by
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
        rfl)

/- Proof sketch. Write `P = finiteFastPolynomial N (multiTaylorCoefficient f)`, `Q` likewise for `g`. By `multiTaylor_remainder_isBigO`, `f - eval P` and `g - eval Q` are `O(‖X‖ ^ (N + 1))`; `f`, `g` and the polynomials are bounded near `0`, so `f g - eval (P * Q) = (f - eval P) g + eval P (g - eval Q)` is `O(‖X‖ ^ (N + 1))` (`IsBigO.mul`, `MvPolynomial.eval_mul`, continuity gives `O(1)`). Apply `multiTaylorCoefficient_eq_zero_of_weighted` with weights `w = 1`, `K = N`, `U = ball 0 ρ'` (the bound `‖h y‖ ≤ C ‖y‖ ^ (N + 1) ≤ C ρ ^ (N + 1) ε ^ (N + 1)` for `‖y i‖ ≤ ε ρ`, from `IsBigO.bound` on a small ball), so the coefficient of the difference vanishes for `|α| ≤ N`; conclude with `multiTaylorCoefficient_sub` and `multiTaylorCoefficient_eval`. -/
/-- Below total degree `N`, the Taylor coefficients of a product of analytic functions are those of the product of their Taylor polynomials of degree `N`. -/
theorem multiTaylorCoefficient_mul {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {f g : ComplexSpace m → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 ρ))
    (N : ℕ) (α : Fin m → ℕ) (hα : ∑ i, α i ≤ N) :
    multiTaylorCoefficient (fun X => f X * g X) α =
      (finiteFastPolynomial N (multiTaylorCoefficient f) *
        finiteFastPolynomial N (multiTaylorCoefficient g)).coeff (Finsupp.equivFunOnFinite.symm α) := by
  let P : MvPolynomial (Fin m) ℂ := finiteFastPolynomial N (multiTaylorCoefficient f)
  let Q : MvPolynomial (Fin m) ℂ := finiteFastPolynomial N (multiTaylorCoefficient g)
  let pfun : ComplexSpace m → ℂ := fun X => MvPolynomial.eval X P
  let qfun : ComplexSpace m → ℂ := fun X => MvPolynomial.eval X Q
  have hremf : (fun X => f X - pfun X) =O[𝓝 0] (fun X : ComplexSpace m => ‖X‖ ^ (N + 1)) := by
    simpa [pfun, P] using multiTaylor_remainder_isBigO hρ hf N
  have hremg : (fun X => g X - qfun X) =O[𝓝 0] (fun X : ComplexSpace m => ‖X‖ ^ (N + 1)) := by
    simpa [qfun, Q] using multiTaylor_remainder_isBigO hρ hg N
  have hpanalytic : AnalyticOnNhd ℂ pfun (Metric.ball 0 ρ) := by
    intro X hX
    exact analyticOnNhd_eval_mvPolynomial P X (Set.mem_univ X)
  have hpqanalytic : AnalyticOnNhd ℂ
      (fun X : ComplexSpace m => MvPolynomial.eval X (P * Q)) (Metric.ball 0 ρ) := by
    intro X hX
    exact analyticOnNhd_eval_mvPolynomial (P * Q) X (Set.mem_univ X)
  have hgbig : g =O[𝓝 0] (fun _ : ComplexSpace m => (1 : ℝ)) :=
    ((hg 0 (Metric.mem_ball_self hρ)).continuousAt).isBigO_one ℝ
  have hpbig : pfun =O[𝓝 0] (fun _ : ComplexSpace m => (1 : ℝ)) :=
    ((hpanalytic 0 (Metric.mem_ball_self hρ)).continuousAt).isBigO_one ℝ
  have hterm₁ : (fun X => (f X - pfun X) * g X) =O[𝓝 0]
      (fun X : ComplexSpace m => ‖X‖ ^ (N + 1)) := by
    simpa [mul_one] using hremf.mul hgbig
  have hterm₂ : (fun X => pfun X * (g X - qfun X)) =O[𝓝 0]
      (fun X : ComplexSpace m => ‖X‖ ^ (N + 1)) := by
    simpa [one_mul] using hpbig.mul hremg
  have hprod : (fun X => f X * g X - MvPolynomial.eval X (P * Q)) =O[𝓝 0]
      (fun X : ComplexSpace m => ‖X‖ ^ (N + 1)) := by
    have h := hterm₁.add hterm₂
    convert h using 1
    ext X
    simp only [pfun, qfun, MvPolynomial.eval_mul]
    ring
  obtain ⟨C, hC⟩ := hprod.bound
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hC
  let r : ℝ := min (ρ / 2) (δ / 2)
  have hrpos : 0 < r := lt_min (by positivity) (by positivity)
  have hrρ : r < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrδ : r < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hdiffanalytic : AnalyticOnNhd ℂ
      (fun X : ComplexSpace m => f X * g X - MvPolynomial.eval X (P * Q))
      (Metric.ball 0 ρ) := by
    intro X hX
    exact ((hf X hX).mul (hg X hX)).sub
      (analyticOnNhd_eval_mvPolynomial (P * Q) X (Set.mem_univ X))
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y : ComplexSpace m,
      (∀ i, ‖y i‖ ≤ ε ^ (fun _ : Fin m => 1) i * r) →
        y ∈ Metric.ball 0 ρ ∧
          ‖f y * g y - MvPolynomial.eval y (P * Q)‖ ≤
            (max C 0 * r ^ (N + 1)) * ε ^ (N + 1) := by
    intro ε hε hε1 y hy
    have hyr : ‖y‖ ≤ ε * r := by
      exact (pi_norm_le_iff_of_nonneg (mul_nonneg hε.le hrpos.le)).2 (by
        simpa using hy)
    have hyρ : ‖y‖ < ρ := by
      calc
        ‖y‖ ≤ ε * r := hyr
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right hε1 hrpos.le
        _ = r := one_mul _
        _ < ρ := hrρ
    constructor
    · exact mem_ball_zero_iff.mpr hyρ
    · have hyδ : dist y 0 < δ := by
        rw [dist_zero_right]
        calc
          ‖y‖ ≤ ε * r := hyr
          _ ≤ 1 * r := mul_le_mul_of_nonneg_right hε1 hrpos.le
          _ = r := one_mul _
          _ < δ := hrδ
      calc
        ‖f y * g y - MvPolynomial.eval y (P * Q)‖ ≤
            C * ‖y‖ ^ (N + 1) := by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg y) _)] using hδ hyδ
        _ ≤ max C 0 * ‖y‖ ^ (N + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg _) _)
        _ ≤ max C 0 * (ε * r) ^ (N + 1) := by
          apply mul_le_mul_of_nonneg_left _ (le_max_right C 0)
          gcongr
        _ = (max C 0 * r ^ (N + 1)) * ε ^ (N + 1) := by
          rw [mul_pow]
          ring
  have hzero := multiTaylorCoefficient_eq_zero_of_weighted hdiffanalytic
    (fun _ : Fin m => 1) N (ρ := r) (C := max C 0 * r ^ (N + 1)) hrpos hbound
    (by simpa using hα)
  have hfganalytic : AnalyticOnNhd ℂ (fun X : ComplexSpace m => f X * g X)
      (Metric.ball 0 ρ) := by
    intro X hX
    exact (hf X hX).mul (hg X hX)
  have hsub := multiTaylorCoefficient_sub (f := fun X : ComplexSpace m => f X * g X)
    (g := fun X : ComplexSpace m => MvPolynomial.eval X (P * Q)) hρ hfganalytic hpqanalytic α
  rw [hsub, multiTaylorCoefficient_eval (P * Q) α] at hzero
  exact sub_eq_zero.mp hzero

end Hilbert16.OneRateLayers
