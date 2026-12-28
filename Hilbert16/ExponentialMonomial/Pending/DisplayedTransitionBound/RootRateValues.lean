import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepExpansionSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateArgument
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScalarSubJetBound
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueAppend
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueSmul
import Hilbert16.ExponentialMonomial.ScaleJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Values and actual argument errors of the root rate exponential -/

noncomputable section

open Classical Set
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {m d k : ℕ}

private theorem value_flatMap_local (v : TermValuation m d) (Z : ℂ)
    {α : Type*} (L : List α) (f : α → TaylorSeries m d) :
    TaylorSeries.value v Z (L.flatMap f) = (L.map fun a => TaylorSeries.value v Z (f a)).sum := by
  induction L with
  | nil => simp [TaylorSeries.value]
  | cons a L ih => simp only [List.flatMap_cons, TaylorSeries.value_append, ih, List.map_cons, List.sum_cons]

private theorem finRange_map_sum {a : ℕ} (f : Fin a → ℂ) :
    ((List.finRange a).map f).sum = ∑ i, f i := by
  induction a with
  | zero => simp [List.finRange_zero]
  | succ a ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (fun t => f 0 + t) (ih (fun i => f i.succ))

theorem BandExpansion.rootRateArgument_value (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (τ : TaylorTerm m d) (v : TermValuation m (d + 1)) (Z : ℂ) :
    TaylorSeries.value v Z (rootRateArgument F K M τ) =
      -∑ l ∈ Finset.univ.filter (fun l : Fin m => d < l.val),
        (τ.rate l : ℂ) * TaylorSeries.value v Z (rateDifference F K M l) := by
  rw [rootRateArgument, value_flatMap_local]
  have heq : ((List.finRange m).map fun l => TaylorSeries.value v Z
      (if d < l.val then TaylorSeries.smul (-(τ.rate l : ℂ)) (rateDifference F K M l) else [])) =
      (List.finRange m).map (fun l => if d < l.val then
        -(τ.rate l : ℂ) * TaylorSeries.value v Z (rateDifference F K M l) else 0) := by
    apply List.map_congr_left
    intro l _
    by_cases hl : d < l.val
    · simp only [ite_eq_left hl, TaylorSeries.value_smul]
    · simp [hl, TaylorSeries.value]
  rw [heq, finRange_map_sum, ← Finset.sum_neg_distrib]
  simp only [Finset.sum_filter, neg_mul, ite_neg, neg_zero]

variable {Tag : Type} {n : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m}

/-- The actual root exponent differs from its original formal argument
by precisely the contributing actual rate errors. -/
theorem rootRateArgument_error_eq (hnext : j.val + 1 < m) (K : BandChildren m j.val)
    (M : ℝ) (τ : TaylorTerm m j.val) (s : CurrentRoom C sign j)
    {terms : List (TaylorTerm m (j.val + 1))}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ terms) (x : ComplexSpace (n + k)) :
    positiveRoomExponent hnext (BandExpansion.rateOnlyTerm τ) s S.room x -
      TaylorSeries.value (S.valuation x) (s.scaleValue j x) (BandExpansion.rootRateArgument F K M τ) =
      ∑ l ∈ Finset.univ.filter (j < ·), -(τ.rate l : ℂ) *
        (s.scaleValue l x - S.room.scaleValue l x -
          TaylorSeries.value (S.valuation x) (s.scaleValue j x) (BandExpansion.rateDifference F K M l)) := by
  rw [BandExpansion.rootRateArgument_value]
  simp only [positiveRoomExponent, BandExpansion.rateOnlyTerm, Pi.zero_apply, Nat.cast_zero,
    zero_mul, Finset.sum_const_zero, zero_sub, neg_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Fin.lt_def]
  ring

/-- Zero parent rates need no approximation. Every other root contribution
keeps the same decay exponent as its actual rate difference error. -/
theorem rootRateArgument_error_subJetBound (hnext : j.val + 1 < m) (K : BandChildren m j.val)
    (parents : List (TaylorTerm m j.val)) (M : ℝ) (τ : TaylorTerm m j.val)
    (s : CurrentRoom C sign j) {terms : List (TaylorTerm m (j.val + 1))}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ terms)
    (hD : deepChildFactorSet K parents ⊆ termFactors terms)
    {x : ComplexSpace (n + k)} (hx : x ∈ s.domain ∩ S.domain)
    (word : List (ComplexDerivativeSlot (n + k))) (Ds : ℝ)
    (hdiff : ∀ l, j < l → τ.rate l ≠ 0 → SubJetBound
      (fun y => s.scaleValue l y - S.room.scaleValue l y -
        TaylorSeries.value (S.valuation y) (s.scaleValue j y) (BandExpansion.rateDifference F K M l))
      x word Ds) :
    SubJetBound (fun y => positiveRoomExponent hnext (BandExpansion.rateOnlyTerm τ) s S.room y -
      TaylorSeries.value (S.valuation y) (s.scaleValue j y) (BandExpansion.rootRateArgument F K M τ))
      x word ((∑ l ∈ Finset.univ.filter (j < ·), ‖(τ.rate l : ℂ)‖) * Ds) := by
  let U := s.domain ∩ S.domain
  have hU : IsOpen U := s.domain_open.inter S.domain_open
  let ds := fun l y => s.scaleValue l y - S.room.scaleValue l y -
    TaylorSeries.value (S.valuation y) (s.scaleValue j y) (BandExpansion.rateDifference F K M l)
  have hds : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (ds l) U := by
    intro l
    exact (((s.scale_smooth l).mono inter_subset_left).sub
      ((S.room.scale_smooth l).mono (fun y hy => ((S.mem_domain y).mp hy.2).1))).sub
      (nonterminalDeepSeries_smooth hnext K parents _ (fun p hp f hf =>
        Finset.mem_union_left _ (BandExpansion.rateDifference_factorsWithin F K M l p hp f hf)) s S hD)
  have hterm : ∀ l ∈ Finset.univ.filter (j < ·),
      SubJetBound (fun y => -(τ.rate l : ℂ) * ds l y) x word (‖(τ.rate l : ℂ)‖ * Ds) := by
    intro l hl
    by_cases hc : τ.rate l = 0
    · simpa [hc] using subJetBound_const (0 : ℂ) x word
    · simpa only [norm_neg] using subJetBound_scalar_mul hU (hds l) hx (-(τ.rate l : ℂ))
        (hdiff l (Finset.mem_filter.mp hl).2 hc)
  have hh := subJetBound_finset_sum (Finset.univ.filter (j < ·)) hU
    (fun l _ => contDiffOn_const.mul (hds l)) hx hterm
  have heq : (fun y => ∑ l ∈ Finset.univ.filter (j < ·), -(τ.rate l : ℂ) * ds l y) =
      fun y => positiveRoomExponent hnext (BandExpansion.rateOnlyTerm τ) s S.room y -
        TaylorSeries.value (S.valuation y) (s.scaleValue j y) (BandExpansion.rootRateArgument F K M τ) :=
    funext fun y => (rootRateArgument_error_eq hnext K M τ s S y).symm
  rw [heq] at hh
  simpa only [Finset.sum_mul] using hh

end Hilbert16.ExponentialMonomial
