import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # The terminal positive expansion has no later-rate contribution -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d k : ℕ}

theorem TaylorSeries.mul_one_right (P : TaylorSeries m d) : mul P one = P := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    simpa only [mul, List.flatMap_cons, one, List.map_cons, List.map_nil, List.append_nil,
      List.singleton_append, add_zero, TaylorTerm.mul_one] using congrArg (p :: ·) ih

theorem TaylorSeries.expTrunc_nil (M : ℝ) : expTrunc M ([] : TaylorSeries m d) = one := by
  simp [expTrunc, expSubOne, powTrunc, mulTrunc, truncate, mul, smul]

theorem TaylorSeries.truncate_idempotent (M : ℝ) (P : TaylorSeries m d) :
    truncate M (truncate M P) = truncate M P := by
  unfold truncate
  rw [List.filter_filter]
  apply List.filter_congr
  intro p _
  simp

/-- A positive cutoff retains the empty product, while every nonempty
background fold already has an outer truncation at that cutoff. -/
theorem BandExpansion.backgroundProduct_truncate_of_pos (K : BandChildren m d)
    (τ : TaylorTerm m d) (M : ℝ) (hM : 0 < M) (ls : List (Fin m)) :
    TaylorSeries.truncate M
      (ls.foldr (fun l acc => TaylorSeries.mulTrunc M (backgroundFactor K M τ l) acc) TaylorSeries.one) =
      ls.foldr (fun l acc => TaylorSeries.mulTrunc M (backgroundFactor K M τ l) acc) TaylorSeries.one := by
  cases ls with
  | nil => simp [TaylorSeries.truncate, TaylorSeries.one, hM]
  | cons l ls => exact TaylorSeries.truncate_idempotent M _

/-- No node lies beyond the final owning band, so the original positive
expansion is exactly its background fold at every positive cutoff. -/
theorem BandExpansion.positiveExpansion_terminal (F : FlagSignature m k)
    (K : BandChildren m d) (hm : d + 1 = m) (M : ℝ) (hM : 0 < M) (τ : TaylorTerm m d) :
    positiveExpansion F K M τ =
      (List.finRange m).foldr (fun l acc => TaylorSeries.mulTrunc M (backgroundFactor K M τ l) acc)
        TaylorSeries.one := by
  have hl : ∀ l : Fin m, ¬d < l.val := fun l => by have := l.isLt; omega
  have hnil : ((List.finRange m).flatMap fun l =>
      if d < l.val then TaylorSeries.smul (-(τ.rate l : ℂ)) (rateDifference F K M l) else []) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro l _
    exact if_neg (hl l)
  rw [positiveExpansion, hnil, TaylorSeries.expTrunc_nil, TaylorSeries.mulTrunc,
    TaylorSeries.mul_one_right, backgroundProduct_truncate_of_pos K τ M hM]

end Hilbert16.ExponentialMonomial
