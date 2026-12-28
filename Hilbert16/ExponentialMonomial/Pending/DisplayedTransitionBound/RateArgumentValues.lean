import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentStructure
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateTranslationExponent
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueAppend
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueMul
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueSmul
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Exact values of formal dependent rate arguments and differences -/

noncomputable section

open Classical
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

/-- The original attached finite list evaluates to its triangular sum. -/
theorem BandExpansion.rateArgument_value (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (l : Fin m) (v : TermValuation m (d + 1)) (Z : ℂ) :
    TaylorSeries.value v Z (rateArgument F K M l) =
      (∑ q ∈ Finset.univ.filter (l < ·),
        (F.coefficient l q : ℂ) * TaylorSeries.value v Z (rateDifference F K M q)) +
      TaylorSeries.value v Z (backgroundIncrement K l) := by
  rw [rateArgument, TaylorSeries.value_append, value_flatMap_local]
  congr 1
  have heq : ((List.finRange m).attach.map fun q =>
      TaylorSeries.value v Z
        (if _h : l < q.1 then TaylorSeries.smul (F.coefficient l q.1 : ℂ)
          (rateDifference F K M q.1) else [])) =
      (List.finRange m).map (fun q => if l < q then
        (F.coefficient l q : ℂ) * TaylorSeries.value v Z (rateDifference F K M q) else 0) := by
    rw [← (List.attach_map_val (l := List.finRange m) (f := fun q => if l < q then
      (F.coefficient l q : ℂ) * TaylorSeries.value v Z (rateDifference F K M q) else 0))]
    apply List.map_congr_left
    intro q _
    by_cases hq : l < q.1
    · simp only [dite_eq_left hq, ite_eq_left hq, TaylorSeries.value_smul]
    · simp [hq, TaylorSeries.value]
  rw [heq, finRange_map_sum, Finset.sum_filter]

/-- All nonconstant exponential terms already lie below their cutoff. -/
theorem TaylorSeries.expSubOne_mem_lt (M : ℝ) (X : TaylorSeries m d)
    (p : ℝ × TaylorTerm m d) (hp : p ∈ expSubOne M X) : p.1 < M := by
  obtain ⟨r, _, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact of_decide_eq_true (List.mem_filter.mp hq).2

/-- The zero-exponent dependent scale causes no further truncation. -/
theorem BandExpansion.rateDifference_value (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (l : Fin m) (hl : l ∉ Set.range F.freeNode)
    (v : TermValuation m (d + 1)) (Z : ℂ) :
    TaylorSeries.value v Z (rateDifference F K M l) =
      (dependentScale F l).value v *
        (TaylorSeries.value v Z (TaylorSeries.expTrunc M (rateArgument F K M l)) - 1) := by
  rw [rateDifference, ite_eq_right hl]
  change TaylorSeries.value v Z (TaylorSeries.truncate M
    (TaylorSeries.mul [(0, dependentScale F l)] (TaylorSeries.expSubOne M (rateArgument F K M l)))) = _
  have htrunc : TaylorSeries.truncate M
      (TaylorSeries.mul [(0, dependentScale F l)] (TaylorSeries.expSubOne M (rateArgument F K M l))) =
      TaylorSeries.mul [(0, dependentScale F l)] (TaylorSeries.expSubOne M (rateArgument F K M l)) := by
    apply List.filter_eq_self.mpr
    intro p hp
    obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
    rcases List.mem_singleton.mp hq with rfl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    simpa only [zero_add, decide_eq_true_eq] using
      TaylorSeries.expSubOne_mem_lt M (rateArgument F K M l) r hr
  rw [htrunc, TaylorSeries.value_mul]
  have hscale : TaylorSeries.value v Z [(0, dependentScale F l)] =
      (dependentScale F l).value v := by simp [TaylorSeries.value, TaylorSeries.weight]
  rw [hscale, TaylorSeries.expTrunc, TaylorSeries.value_append, TaylorSeries.value_one]
  ring

end Hilbert16.ExponentialMonomial
