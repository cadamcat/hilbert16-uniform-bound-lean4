import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ExponentialPowerOccurrence
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Literal argument occurrences of a dependent rate difference -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.BandExpansion

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- The original positive formal argument before the exponential at a
dependent node. Its later-rate summands retain their original scalar factors. -/
def rateArgument (F : FlagSignature m k) (K : BandChildren m d) (M : ℝ) (l : Fin m) :
    TaylorSeries m (d + 1) :=
  (List.finRange m).attach.flatMap (fun q =>
    if _h : l < q.1 then TaylorSeries.smul (F.coefficient l q.1 : ℂ) (rateDifference F K M q.1)
    else []) ++ backgroundIncrement K l

theorem rateArgument_positive (F : FlagSignature m k) (K : BandChildren m d) (M : ℝ) (l : Fin m) :
    TaylorSeries.Positive (rateArgument F K M l) := by
  apply TaylorSeries.positive_append
  · apply TaylorSeries.positive_flatMap
    intro q _
    split_ifs
    · exact TaylorSeries.positive_smul _ (rateDifference_positive F K M q.1)
    · exact TaylorSeries.positive_nil
  · exact backgroundIncrement_positive K l

theorem rateArgument_later_occurrence (F : FlagSignature m k) (K : BandChildren m d) (M : ℝ)
    (l q : Fin m) (hlq : l < q) (a : ℝ) (σ : TaylorTerm m (d + 1))
    (hσ : (a, σ) ∈ rateDifference F K M q) :
    (a, σ.smul (F.coefficient l q : ℂ)) ∈ rateArgument F K M l := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨⟨q, by simp⟩, by simp, ?_⟩
  simp only [dite_eq_left hlq]
  exact List.mem_map.mpr ⟨(a, σ), hσ, rfl⟩

theorem rateArgument_background_occurrence (F : FlagSignature m k) (K : BandChildren m d) (M : ℝ)
    (l : Fin m) (a : ℝ) (σ : TaylorTerm m (d + 1))
    (hσ : (a, σ) ∈ backgroundIncrement K l) : (a, σ) ∈ rateArgument F K M l :=
  List.mem_append_right _ hσ

/-- Multiplication by the dependent scale adds no raw atlas factor. -/
theorem rateDifference_exponential_occurrence (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (l : Fin m) (hl : l ∉ Set.range F.freeNode)
    (a : ℝ) (σ : TaylorTerm m (d + 1)) (ha : a < M)
    (hσ : (a, σ) ∈ TaylorSeries.expSubOne M (rateArgument F K M l)) :
    (a, (dependentScale F l).mul σ) ∈ rateDifference F K M l := by
  rw [rateDifference, ite_eq_right hl]
  apply List.mem_filter.mpr
  refine ⟨?_, by simpa using ha⟩
  simpa only [zero_add, rateArgument] using TaylorSeries.mul_occurrence
    (List.mem_singleton_self (0, dependentScale F l)) hσ

theorem rateDifference_argument_occurrence (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (l : Fin m) (hl : l ∉ Set.range F.freeNode)
    (a : ℝ) (σ : TaylorTerm m (d + 1)) (ha : a < M)
    (hσ : (a, σ) ∈ rateArgument F K M l) :
    (a, (dependentScale F l).mul σ) ∈ rateDifference F K M l :=
  rateDifference_exponential_occurrence F K M l hl a σ ha
    (TaylorSeries.expSubOne_linear_occurrence _ M a σ ha hσ)

theorem rateDifference_occurrence_lt (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (l : Fin m) (a : ℝ) (σ : TaylorTerm m (d + 1))
    (hσ : (a, σ) ∈ rateDifference F K M l) : a < M := by
  rw [rateDifference] at hσ
  split_ifs at hσ with hl
  · exact False.elim (List.not_mem_nil hσ)
  · exact of_decide_eq_true (List.mem_filter.mp hσ).2

end Hilbert16.ExponentialMonomial.BandExpansion
