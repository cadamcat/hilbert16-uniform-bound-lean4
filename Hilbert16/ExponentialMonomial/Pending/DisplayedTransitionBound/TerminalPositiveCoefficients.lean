import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveSupport
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowExponential
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowProductTruncate
import Hilbert16.ExponentialMonomial.Pending.TaylorPositiveExpansionCoefficients
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Terminal positive coefficients from equal background increments -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- Scalar multiplication preserves agreement of evaluated coefficients. -/
theorem TaylorSeries.CoefficientsEqBelow.smul
    (v : TermValuation m d) (N : ℝ) (a : ℂ) (x y : TaylorSeries m d)
    (hxy : CoefficientsEqBelow v N x y) :
    CoefficientsEqBelow v N (smul a x) (smul a y) := by
  have hcoeff (c : ℝ) (P : TaylorSeries m d) :
      coeffAt c (TaylorSeries.smul a P) = (coeffAt c P).map (TaylorTerm.smul a) := by
    simp [coeffAt, TaylorSeries.smul, List.filter_map, Function.comp_def]
  have hterm (τ : TaylorTerm m d) : (TaylorTerm.smul a τ).value v = a * τ.value v := by
    dsimp [TaylorTerm.value, TaylorTerm.smul]
    ring
  have hsum : ∀ ts : List (TaylorTerm m d),
      (ts.map fun τ => a * τ.value v).sum = a * (ts.map fun τ => τ.value v).sum := by
    intro ts
    induction ts with
    | nil => simp
    | cons τ ts ih => simp [ih, mul_add]
  intro c hc
  unfold coefficientValue
  rw [hcoeff, hcoeff]
  simp only [List.map_map, Function.comp_def, hterm, hsum]
  exact congrArg (a * ·) (hxy c hc)

/-- Background exponentials preserve coefficient agreement up to the
smaller of the two explicit truncation budgets. -/
theorem BandExpansion.backgroundFactor_coefficients_congr
    (v : TermValuation m (d + 1)) (K1 K2 : BandChildren m d)
    (N M1 M2 : ℝ) (hN1 : N ≤ M1) (hN2 : N ≤ M2)
    (τ : TaylorTerm m d) (l : Fin m)
    (hinc : TaylorSeries.CoefficientsEqBelow v N (backgroundIncrement K1 l) (backgroundIncrement K2 l)) :
    TaylorSeries.CoefficientsEqBelow v N (backgroundFactor K1 M1 τ l) (backgroundFactor K2 M2 τ l) := by
  unfold backgroundFactor
  by_cases hzero : τ.background l = 0
  · simp only [if_pos hzero]
    exact fun _ _ => rfl
  · simp only [if_neg hzero]
    exact TaylorSeries.CoefficientsEqBelow.expTrunc v N M1 M2 _ _ hN1 hN2
      (TaylorSeries.positive_smul _ (backgroundIncrement_positive K1 l))
      (TaylorSeries.positive_smul _ (backgroundIncrement_positive K2 l))
      (TaylorSeries.CoefficientsEqBelow.smul v N _ _ _ hinc)

/-- At the final band coefficient agreement of the positive increments is
enough for the complete positive expansion, with arbitrary real cutoffs. -/
theorem BandExpansion.positiveExpansion_terminal_coefficients_congr
    (F : FlagSignature m k) (hm : d + 1 = m)
    (v : TermValuation m (d + 1)) (K1 K2 : BandChildren m d)
    (N M1 M2 : ℝ) (hN1 : N ≤ M1) (hN2 : N ≤ M2) (τ : TaylorTerm m d)
    (hinc : ∀ l, TaylorSeries.CoefficientsEqBelow v N (backgroundIncrement K1 l) (backgroundIncrement K2 l)) :
    TaylorSeries.CoefficientsEqBelow v N
      (positiveExpansion F K1 M1 τ) (positiveExpansion F K2 M2 τ) := by
  have hbg : ∀ ls : List (Fin m), TaylorSeries.CoefficientsEqBelow v N
      (ls.foldr (fun l acc => TaylorSeries.mulTrunc M1 (backgroundFactor K1 M1 τ l) acc) TaylorSeries.one)
      (ls.foldr (fun l acc => TaylorSeries.mulTrunc M2 (backgroundFactor K2 M2 τ l) acc) TaylorSeries.one) := by
    intro ls
    induction ls with
    | nil => exact fun _ _ => rfl
    | cons l ls ih =>
      simpa only [List.foldr_cons] using TaylorSeries.CoefficientsEqBelow.mulTrunc
        v N M1 M2 0 0 _ _ _ _ hN1 hN2
        (backgroundFactor_lowerBound K1 M1 τ l) (backgroundFactor_lowerBound K2 M2 τ l)
        (backgrounds_lowerBound K1 M1 τ ls) (backgrounds_lowerBound K2 M2 τ ls)
        (by simpa using backgroundFactor_coefficients_congr v K1 K2 N M1 M2 hN1 hN2 τ l (hinc l))
        (by simpa using ih)
  have hnil (K : BandChildren m d) (M : ℝ) :
      ((List.finRange m).flatMap fun l =>
        if d < l.val then TaylorSeries.smul (-(τ.rate l : ℂ)) (rateDifference F K M l) else []) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro l _
    have hl : ¬d < l.val := by have := l.isLt; omega
    exact if_neg hl
  simp only [positiveExpansion, hnil, TaylorSeries.expTrunc_nil]
  apply TaylorSeries.CoefficientsEqBelow.mulTrunc v N M1 M2 0 0 _ _ _ _ hN1 hN2
  · exact backgrounds_lowerBound K1 M1 τ _
  · exact backgrounds_lowerBound K2 M2 τ _
  · exact TaylorSeries.lowerBound_one
  · exact TaylorSeries.lowerBound_one
  · simpa using hbg (List.finRange m)
  · exact fun _ _ => rfl

/-- The positive expansion always has nonnegative support, including
cutoffs at or below zero. -/
theorem BandExpansion.positiveExpansion_nonnegative
    (F : FlagSignature m k) (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d) :
    TaylorSeries.LowerBound 0 (positiveExpansion F K M τ) := by
  unfold positiveExpansion
  have hr : TaylorSeries.LowerBound 0
      (TaylorSeries.expTrunc M ((List.finRange m).flatMap fun l =>
        if d < l.val then TaylorSeries.smul (-(τ.rate l : ℂ)) (rateDifference F K M l) else [])) := by
    apply TaylorSeries.lowerBound_expTrunc
    apply TaylorSeries.lowerBound_flatMap
    intro l _
    split_ifs
    · exact TaylorSeries.lowerBound_smul _ (rateDifference_lowerBound F K M l)
    · exact TaylorSeries.lowerBound_nil 0
  simpa only [zero_add] using TaylorSeries.lowerBound_mulTrunc
    (backgrounds_lowerBound K M τ (List.finRange m)) hr

end Hilbert16.ExponentialMonomial
