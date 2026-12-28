import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepExpansionSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PolynomialArgumentError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentValues
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScalarSubJetBound
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.ScaleJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.AmbientRateTranslation
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # The triangular argument error is the sum of later rate errors -/

noncomputable section

open Classical Set
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m}

/-- No Taylor operation is needed when comparing the two arguments:
only the original background error and the later rate errors remain. -/
theorem rateArgument_error_eq (hnext : j.val + 1 < m) (K : BandChildren m j.val)
    (M : ℝ) (l : Fin m) (s : CurrentRoom C sign j)
    {terms : List (TaylorTerm m (j.val + 1))}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ terms) (x : ComplexSpace (n + k)) :
    s.translationExponent S.room l x -
      TaylorSeries.value (S.valuation x) (s.scaleValue j x) (BandExpansion.rateArgument F K M l) =
      (∑ q ∈ Finset.univ.filter (l < ·), (F.coefficient l q : ℂ) *
        (s.scaleValue q x - S.room.scaleValue q x -
          TaylorSeries.value (S.valuation x) (s.scaleValue j x) (BandExpansion.rateDifference F K M q))) +
      (backgroundRoomIncrement hnext l s S.room x -
        TaylorSeries.value (S.valuation x) (s.scaleValue j x) (BandExpansion.backgroundIncrement K l)) := by
  rw [BandExpansion.rateArgument_value]
  simp only [CurrentRoom.translationExponent, backgroundRoomIncrement, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Descending argument errors add with their actual flag coefficients.
Zero flag edges need no bound on their rate error. -/
theorem rateArgument_error_subJetBound (hnext : j.val + 1 < m) (K : BandChildren m j.val)
    (parents : List (TaylorTerm m j.val)) (M : ℝ) (l : Fin m)
    (s : CurrentRoom C sign j) {terms : List (TaylorTerm m (j.val + 1))}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ terms)
    (hD : deepChildFactorSet K parents ⊆ termFactors terms)
    {x : ComplexSpace (n + k)} (hx : x ∈ s.domain ∩ S.domain)
    (word : List (ComplexDerivativeSlot (n + k))) (Ei : ℝ) (Es : Fin m → ℝ)
    (hinc : SubJetBound (fun y => backgroundRoomIncrement hnext l s S.room y -
      TaylorSeries.value (S.valuation y) (s.scaleValue j y) (BandExpansion.backgroundIncrement K l)) x word Ei)
    (hdiff : ∀ q, l < q → F.coefficient l q ≠ 0 → SubJetBound
      (fun y => s.scaleValue q y - S.room.scaleValue q y -
        TaylorSeries.value (S.valuation y) (s.scaleValue j y) (BandExpansion.rateDifference F K M q))
      x word (Es q)) :
    SubJetBound (fun y => s.translationExponent S.room l y -
      TaylorSeries.value (S.valuation y) (s.scaleValue j y) (BandExpansion.rateArgument F K M l)) x word
      ((∑ q ∈ Finset.univ.filter (l < ·), ‖(F.coefficient l q : ℂ)‖ * Es q) + Ei) := by
  let U := s.domain ∩ S.domain
  have hU : IsOpen U := s.domain_open.inter S.domain_open
  let ds := fun q y => s.scaleValue q y - S.room.scaleValue q y -
    TaylorSeries.value (S.valuation y) (s.scaleValue j y) (BandExpansion.rateDifference F K M q)
  have hds : ∀ q, ContDiffOn ℝ (⊤ : ℕ∞) (ds q) U := by
    intro q
    exact (((s.scale_smooth q).mono inter_subset_left).sub
      ((S.room.scale_smooth q).mono (fun y hy => ((S.mem_domain y).mp hy.2).1))).sub
      (nonterminalDeepSeries_smooth hnext K parents _ (fun p hp f hf =>
        Finset.mem_union_left _ (BandExpansion.rateDifference_factorsWithin F K M q p hp f hf)) s S hD)
  have hbs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => backgroundRoomIncrement hnext l s S.room y -
        TaylorSeries.value (S.valuation y) (s.scaleValue j y) (BandExpansion.backgroundIncrement K l)) U :=
    (((currentRoom_background_value_smooth s l).mono inter_subset_left).sub
      ((currentRoom_background_value_smooth S.room l).mono
        (fun y hy => ((S.mem_domain y).mp hy.2).1))).sub
      (nonterminalDeepSeries_smooth hnext K parents _ (fun p hp f hf =>
        Finset.mem_union_left _ (BandExpansion.backgroundIncrement_factorsWithin K l p hp f hf)) s S hD)
  have hterm : ∀ q ∈ Finset.univ.filter (l < ·),
      SubJetBound (fun y => (F.coefficient l q : ℂ) * ds q y) x word
        (‖(F.coefficient l q : ℂ)‖ * Es q) := by
    intro q hq
    by_cases hc : F.coefficient l q = 0
    · simpa [hc] using subJetBound_const (0 : ℂ) x word
    · exact subJetBound_scalar_mul hU (hds q) hx (F.coefficient l q : ℂ)
        (hdiff q (Finset.mem_filter.mp hq).2 hc)
  have hsum := subJetBound_finset_sum (Finset.univ.filter (l < ·)) hU
    (fun q _ => contDiffOn_const.mul (hds q)) hx hterm
  have hh := subJetBound_add hU
    (ContDiffOn.sum fun q _ => contDiffOn_const.mul (hds q)) hbs hx hsum hinc
  have heq : (fun y => (∑ q ∈ Finset.univ.filter (l < ·), (F.coefficient l q : ℂ) * ds q y) +
      (backgroundRoomIncrement hnext l s S.room y -
        TaylorSeries.value (S.valuation y) (s.scaleValue j y) (BandExpansion.backgroundIncrement K l))) =
      fun y => s.translationExponent S.room l y -
        TaylorSeries.value (S.valuation y) (s.scaleValue j y) (BandExpansion.rateArgument F K M l) := by
    funext y
    exact (rateArgument_error_eq hnext K M l s S y).symm
  rw [heq] at hh
  exact hh

end Hilbert16.ExponentialMonomial
