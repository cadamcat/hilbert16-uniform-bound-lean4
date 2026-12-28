import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateArgument
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Literal occurrences of background suffix products -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.BandExpansion

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- The original truncated background product in a specified ordering. -/
def backgroundProduct (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d)
    (ls : List (Fin m)) : TaylorSeries m (d + 1) :=
  ls.foldr (fun l acc => TaylorSeries.mulTrunc M (backgroundFactor K M τ l) acc) TaylorSeries.one

/-- Every background product term lies below a positive cutoff, including
the constant product for an empty list. -/
theorem backgroundProduct_mem_lt (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d)
    (hM : 0 < M) (ls : List (Fin m)) (p : ℝ × TaylorTerm m (d + 1))
    (hp : p ∈ backgroundProduct K M τ ls) : p.1 < M := by
  cases ls with
  | nil =>
      have he : p.1 = 0 := congrArg Prod.fst (List.mem_singleton.mp hp)
      simpa only [he] using hM
  | cons l ls => exact of_decide_eq_true (List.mem_filter.mp hp).2

/-- A scalar factor also has no term at or above a positive cutoff. -/
theorem backgroundFactor_mem_lt (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d)
    (hM : 0 < M) (l : Fin m) (p : ℝ × TaylorTerm m (d + 1))
    (hp : p ∈ backgroundFactor K M τ l) : p.1 < M := by
  unfold backgroundFactor at hp
  split_ifs at hp
  · have he : p.1 = 0 := congrArg Prod.fst (List.mem_singleton.mp hp)
    simpa only [he] using hM
  · rw [← TaylorSeries.truncate_expTrunc_of_pos M hM _] at hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2

/-- Prefixing constant choices extends every retained suffix occurrence
without changing its literal coefficient or factor list. -/
theorem backgroundProduct_occurrence_append (K : BandChildren m d) (M : ℝ)
    (τ : TaylorTerm m d) (pre ls : List (Fin m))
    (a : ℝ) (σ : TaylorTerm m (d + 1)) (ha : a < M)
    (hσ : (a, σ) ∈ backgroundProduct K M τ ls) :
    (a, σ) ∈ backgroundProduct K M τ (pre ++ ls) := by
  induction pre with
  | nil => exact hσ
  | cons l pre ih =>
      apply List.mem_filter.mpr
      refine ⟨?_, by simpa using ha⟩
      change (a, σ) ∈ TaylorSeries.mul (backgroundFactor K M τ l)
        (backgroundProduct K M τ (pre ++ ls))
      simpa only [zero_add, TaylorTerm.one_mul] using
        TaylorSeries.mul_occurrence (one_mem_backgroundFactor K M τ l) ih

/-- A full background product occurrence survives the constant root
rate exponential and the last positive truncation. -/
theorem backgroundProduct_occurrence (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (τ : TaylorTerm m d) (a : ℝ) (σ : TaylorTerm m (d + 1)) (ha : a < M)
    (hσ : (a, σ) ∈ backgroundProduct K M τ (List.finRange m)) :
    (a, σ) ∈ positiveExpansion F K M τ := by
  apply List.mem_filter.mpr
  refine ⟨?_, by simpa using ha⟩
  simpa only [backgroundProduct, add_zero, TaylorTerm.mul_one] using
    TaylorSeries.mul_occurrence hσ (TaylorSeries.one_mem_expTrunc _ _)

/-- Every retained suffix occurrence is an occurrence of the original
whole positive expansion. -/
theorem backgroundProduct_suffix_occurrence (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (τ : TaylorTerm m d) (pre ls : List (Fin m))
    (hsplit : List.finRange m = pre ++ ls)
    (a : ℝ) (σ : TaylorTerm m (d + 1)) (ha : a < M)
    (hσ : (a, σ) ∈ backgroundProduct K M τ ls) :
    (a, σ) ∈ positiveExpansion F K M τ := by
  apply backgroundProduct_occurrence F K M τ a σ ha
  rw [hsplit]
  exact backgroundProduct_occurrence_append K M τ pre ls a σ ha hσ

end Hilbert16.ExponentialMonomial.BandExpansion
