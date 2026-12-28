import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowProduct
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowProductTruncate
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientProductCongruence
import Hilbert16.ExponentialMonomial.Pending.TaylorExponentialCoefficientPadding
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorPolynomialSeries
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Analytic Taylor orders preserve the formal coefficients -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

private theorem coefficientValue_smul_local
    {m d : ℕ} (v : TermValuation m d) (c : ℝ) (a : ℂ)
    (x : TaylorSeries m d) :
    TaylorSeries.coefficientValue v c (TaylorSeries.smul a x) =
      a * TaylorSeries.coefficientValue v c x := by
  have hcoeff : TaylorSeries.coeffAt c (TaylorSeries.smul a x) =
      (TaylorSeries.coeffAt c x).map (TaylorTerm.smul a) := by
    simp [TaylorSeries.coeffAt, TaylorSeries.smul, List.filter_map,
      List.map_map, Function.comp_def]
  have hterm (τ : TaylorTerm m d) :
      (TaylorTerm.smul a τ).value v = a * TaylorTerm.value v τ := by
    cases τ with
    | mk coeff factors background rate =>
      simp [TaylorTerm.smul, TaylorTerm.value]
      ring
  rw [TaylorSeries.coefficientValue, hcoeff]
  simp only [List.map_map, Function.comp_def]
  have hsum (l : List (TaylorTerm m d)) :
      (l.map fun τ => (TaylorTerm.smul a τ).value v).sum =
        a * (l.map fun τ => TaylorTerm.value v τ).sum := by
    induction l with
    | nil => simp
    | cons τ l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hterm τ, ih]
      ring
  exact hsum (TaylorSeries.coeffAt c x)

private theorem coefficientValue_append_local
    {m d : ℕ} (v : TermValuation m d) (c : ℝ)
    (x y : TaylorSeries m d) :
    TaylorSeries.coefficientValue v c (x ++ y) =
      TaylorSeries.coefficientValue v c x + TaylorSeries.coefficientValue v c y := by
  simp [TaylorSeries.coefficientValue, TaylorSeries.coeffAt, List.filter_append,
    List.map_append, List.sum_append]

private theorem coefficientValue_flatMap_local
    {m d : ℕ} (v : TermValuation m d) (c : ℝ) {α : Type}
    (l : List α) (f : α → TaylorSeries m d) :
    TaylorSeries.coefficientValue v c (l.flatMap f) =
      (l.map fun a => TaylorSeries.coefficientValue v c (f a)).sum := by
  induction l with
  | nil => simp [TaylorSeries.coefficientValue, TaylorSeries.coeffAt]
  | cons a l ih =>
    rw [List.flatMap_cons, coefficientValue_append_local, ih]
    simp

private theorem coefficientValue_truncate_local
    {m d : ℕ} (v : TermValuation m d) (M c : ℝ)
    (x : TaylorSeries m d) (hc : c < M) :
    TaylorSeries.coefficientValue v c (TaylorSeries.truncate M x) =
      TaylorSeries.coefficientValue v c x := by
  unfold TaylorSeries.coefficientValue
  rw [TaylorSeries.coeffAt_truncate hc]

private theorem fullPower_coefficients_local
    {m d : ℕ} (v : TermValuation m d) (M : ℝ) (x : TaylorSeries m d)
    (hx : TaylorSeries.LowerBound 0 x) (n : ℕ) :
    TaylorSeries.CoefficientsEqBelow v M
      (TaylorSeries.powTrunc M x n) (TaylorSeries.fullPower x n) := by
  have hbound : ∀ n, TaylorSeries.LowerBound 0 (TaylorSeries.fullPower x n) := by
    intro n
    induction n with
    | zero => exact TaylorSeries.lowerBound_one
    | succ n ih =>
      simpa [TaylorSeries.fullPower] using
        (TaylorSeries.lowerBound_mul (L := 0) (L' := 0) ih hx)
  induction n with
  | zero =>
    intro c hc
    rfl
  | succ n ih =>
    have hmul := TaylorSeries.CoefficientsEqBelow.mul v M 0 0
      (TaylorSeries.powTrunc M x n) (TaylorSeries.fullPower x n) x x
      (TaylorSeries.lowerBound_powTrunc (M := M) hx n) (hbound n) hx hx
      (by simpa only [sub_zero] using ih)
      (by intro c hc; rfl)
    intro c hc
    change TaylorSeries.coefficientValue v c
        (TaylorSeries.truncate M
          (TaylorSeries.mul (TaylorSeries.powTrunc M x n) x)) =
      TaylorSeries.coefficientValue v c
        (TaylorSeries.mul (TaylorSeries.fullPower x n) x)
    rw [coefficientValue_truncate_local v M c _ hc]
    exact hmul c hc

private theorem sum_range_succ_decomp (q : ℕ) (f : ℕ → ℂ) :
    ((List.range (q + 1)).map f).sum =
      f 0 + ((List.range q).map fun r => f (r + 1)).sum := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hleft :
        ((List.range ((q + 1) + 1)).map f).sum =
          ((List.range (q + 1)).map f).sum + f (q + 1) := by
      rw [List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    have hright :
        ((List.range (q + 1)).map (fun r => f (r + 1))).sum =
          ((List.range q).map (fun r => f (r + 1))).sum + f (q + 1) := by
      rw [List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    calc
      ((List.range (Nat.succ q + 1)).map f).sum =
          ((List.range (q + 1)).map f).sum + f (q + 1) := by
        simpa [Nat.succ_eq_add_one] using hleft
      _ = f 0 + ((List.range (q + 1)).map fun r => f (r + 1)).sum := by
        rw [ih]
        calc
          f 0 + ((List.range q).map fun r => f (r + 1)).sum + f (q + 1) =
              f 0 + (((List.range q).map fun r => f (r + 1)).sum + f (q + 1)) := by
            ring
          _ = f 0 + ((List.range (q + 1)).map fun r => f (r + 1)).sum := by
            rw [← hright]

/-- Pad expSubOne to N - 1 with its existing exact coefficient formula.
Use fullPower_coefficients on each positive degree, and split the degree-zero
term of range N. hN makes N positive and bounds the padded range. Keep the
factorials and every original occurrence; no equality of finite lists is used.
Source: 04-calculus.tex:245–277,299–313,325–346. -/
theorem TaylorSeries.exponentialPolynomial_coefficients {m d : ℕ}
    (v : TermValuation m d) (M : ℝ) (x : TaylorSeries m d)
    (hx : TaylorSeries.Positive x) (N : ℕ)
    (hN : TaylorSeries.taylorDegree M x + 1 ≤ N) :
    TaylorSeries.CoefficientsEqBelow v M
      (TaylorSeries.expTrunc M x) (TaylorSeries.exponentialPolynomial N x) := by
  cases N with
  | zero => omega
  | succ q =>
    intro c hc
    have hdegree : TaylorSeries.taylorDegree M x ≤ q := by omega
    have hpad := TaylorSeries.expSubOne_coefficient_padded v M c x hx hc q hdegree
    let f : ℕ → ℂ := fun n =>
      ((Nat.factorial n : ℂ)⁻¹) *
        TaylorSeries.coefficientValue v c (TaylorSeries.fullPower x n)
    have hpoly :
        TaylorSeries.coefficientValue v c (TaylorSeries.exponentialPolynomial (q + 1) x) =
          ((List.range (q + 1)).map f).sum := by
      simp [f, TaylorSeries.exponentialPolynomial, coefficientValue_flatMap_local,
        coefficientValue_smul_local]
    have hterms :
        ((List.range q).map fun r => f (r + 1)).sum =
          ((List.range q).map fun r =>
            ((Nat.factorial (r + 1) : ℂ)⁻¹) *
              TaylorSeries.coefficientValue v c
                (TaylorSeries.powTrunc M x (r + 1))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro r hr
      dsimp [f]
      rw [← fullPower_coefficients_local v M x hx.lowerBound (r + 1) c hc]
    calc
      TaylorSeries.coefficientValue v c (TaylorSeries.expTrunc M x) =
          TaylorSeries.coefficientValue v c TaylorSeries.one +
            TaylorSeries.coefficientValue v c (TaylorSeries.expSubOne M x) := by
        rw [TaylorSeries.expTrunc, coefficientValue_append_local]
      _ = TaylorSeries.coefficientValue v c TaylorSeries.one +
            ((List.range q).map fun r =>
              ((Nat.factorial (r + 1) : ℂ)⁻¹) *
                TaylorSeries.coefficientValue v c
                  (TaylorSeries.powTrunc M x (r + 1))).sum := by
        rw [hpad]
      _ = TaylorSeries.coefficientValue v c TaylorSeries.one +
            ((List.range q).map fun r => f (r + 1)).sum := by
        rw [← hterms]
      _ = TaylorSeries.coefficientValue v c (TaylorSeries.exponentialPolynomial (q + 1) x) := by
        rw [hpoly, sum_range_succ_decomp]
        simp [f, TaylorSeries.fullPower]

end Hilbert16.ExponentialMonomial
