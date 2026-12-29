import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveSeedOccurrence
/-! # Repeated background seeds in the original positive expansion -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d k : ℕ}

namespace TaylorSeries

/-- The original finite exponential always contains its constant one. -/
theorem one_mem_expTrunc (X : TaylorSeries m d) (M : ℝ) :
    (0, TaylorTerm.one) ∈ expTrunc M X :=
  List.mem_append_left _ (List.mem_singleton_self _)

/-- Literal membership in a product, before coefficients are collected. -/
theorem mul_occurrence {X Y : TaylorSeries m d} {a b : ℝ} {τ σ : TaylorTerm m d}
    (hτ : (a, τ) ∈ X) (hσ : (b, σ) ∈ Y) :
    (a + b, τ.mul σ) ∈ mul X Y :=
  List.mem_flatMap.mpr ⟨(a, τ), hτ, List.mem_map.mpr ⟨(b, σ), hσ, rfl⟩⟩

end TaylorSeries

namespace BandExpansion

/-- Every original background factor retains constant one. -/
theorem one_mem_backgroundFactor (K : BandChildren m d) (M : ℝ)
    (τ : TaylorTerm m d) (l : Fin m) :
    (0, TaylorTerm.one) ∈ backgroundFactor K M τ l := by
  unfold backgroundFactor
  split
  · exact List.mem_singleton_self _
  · exact TaylorSeries.one_mem_expTrunc _ _

/-- The original truncated background product retains constant one at a
positive cutoff, for every ordering of its finite factors. -/
theorem one_mem_backgrounds (K : BandChildren m d) (M : ℝ) (hM : 0 < M)
    (τ : TaylorTerm m d) (ls : List (Fin m)) :
    (0, TaylorTerm.one) ∈ ls.foldr
      (fun l acc => TaylorSeries.mulTrunc M (backgroundFactor K M τ l) acc) TaylorSeries.one := by
  induction ls with
  | nil => exact List.mem_singleton_self _
  | cons l ls ih =>
      apply List.mem_filter.mpr
      refine ⟨?_, by simpa using hM⟩
      simpa only [zero_add, TaylorTerm.one_mul] using
        TaylorSeries.mul_occurrence (one_mem_backgroundFactor K M τ l) ih

/-- An original background factor occurrence survives multiplication by
the constant terms of all the other background factors. -/
theorem backgroundFactor_mem_backgrounds (K : BandChildren m d) (M : ℝ)
    (τ : TaylorTerm m d) (l : Fin m) (ls : List (Fin m)) (hl : l ∈ ls)
    (a : ℝ) (σ : TaylorTerm m (d + 1)) (ha : a < M)
    (hσ : (a, σ) ∈ backgroundFactor K M τ l) (hM : 0 < M) :
    (a, σ) ∈ ls.foldr
      (fun q acc => TaylorSeries.mulTrunc M (backgroundFactor K M τ q) acc) TaylorSeries.one := by
  induction ls with
  | nil => cases hl
  | cons q ls ih =>
      apply List.mem_filter.mpr
      refine ⟨?_, by simpa using ha⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · simpa only [add_zero, TaylorTerm.mul_one] using
          TaylorSeries.mul_occurrence hσ (one_mem_backgrounds K M hM τ ls)
      · simpa only [zero_add, TaylorTerm.one_mul] using
          TaylorSeries.mul_occurrence (one_mem_backgroundFactor K M τ q) (ih hl)

end BandExpansion

end Hilbert16.ExponentialMonomial
