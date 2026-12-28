import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinExponential
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Support of the finite background product -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d : ℕ}

/-- At a positive cutoff the explicit constant of the exponential is retained,
and every other term has already passed through a truncated product. -/
theorem TaylorSeries.truncate_expTrunc_of_pos (M : ℝ) (hM : 0 < M)
    (x : TaylorSeries m d) : truncate M (expTrunc M x) = expTrunc M x := by
  apply List.filter_eq_self.mpr
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · have hp0 : p.1 = 0 := by simpa [one] using congrArg Prod.fst (List.mem_singleton.mp hp)
    exact decide_eq_true (by simpa only [hp0] using hM)
  · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    have hcut : q.1 < M := of_decide_eq_true (List.mem_filter.mp hq).2
    exact decide_eq_true hcut

/-- The finite set of all zero-prefix background children. -/
def backgroundChildFactorSet (K : BandChildren m d) : Finset (Fin m × Space (d + 1)) :=
  Finset.univ.biUnion fun l => (K.kids l 0).image fun a => (l, Fin.snoc (0 : Space d) a)

/-- Positive background increments use only their original children. -/
theorem BandExpansion.backgroundIncrement_factorsWithin (K : BandChildren m d) (l : Fin m) :
    TaylorSeries.FactorsWithin (backgroundChildFactorSet K) (backgroundIncrement K l) := by
  intro p hp f hf
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  have haK := Finset.mem_toList.mp (List.mem_filter.mp ha).1
  simp only [TaylorTerm.factor, List.mem_singleton] at hf
  subst f
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, Finset.mem_image.mpr ⟨a, haK, rfl⟩⟩

/-- Every scalar formal background exponential keeps that same factor set. -/
theorem BandExpansion.backgroundFactor_factorsWithin (K : BandChildren m d) (M : ℝ)
    (τ : TaylorTerm m d) (l : Fin m) :
    TaylorSeries.FactorsWithin (backgroundChildFactorSet K) (backgroundFactor K M τ l) := by
  unfold backgroundFactor
  split
  · exact (TaylorSeries.factorsWithin_basic _).1
  · exact (TaylorSeries.factorsWithin_exponential _ _
      ((TaylorSeries.factorsWithin_basic _).2.2.1 _ _
        (backgroundIncrement_factorsWithin K l))).2.2 M

/-- Folding the original truncated products creates no other atlas factors. -/
theorem BandExpansion.backgroundProduct_factorsWithin (K : BandChildren m d) (M : ℝ)
    (τ : TaylorTerm m d) (ls : List (Fin m)) :
    TaylorSeries.FactorsWithin (backgroundChildFactorSet K)
      (ls.foldr (fun l acc => TaylorSeries.mulTrunc M (backgroundFactor K M τ l) acc)
        TaylorSeries.one) := by
  induction ls with
  | nil => exact (TaylorSeries.factorsWithin_basic _).1
  | cons l ls ih =>
    exact (TaylorSeries.factorsWithin_basic _).2.2.2.2.1 M _
      ((TaylorSeries.factorsWithin_basic _).2.2.2.1 _ _
        (backgroundFactor_factorsWithin K M τ l) ih)

end Hilbert16.ExponentialMonomial
