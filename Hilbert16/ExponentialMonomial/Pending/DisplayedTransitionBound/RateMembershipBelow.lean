import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ExponentialMembershipBelow
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SeriesMembershipBelow
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Literal rate-difference terms from common positive increments -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- Descending formal rate differences retain the same individual terms
below any common cutoff, including their raw factors and scalar coefficients. -/
theorem BandExpansion.rateDifference_members_congr
    (F : FlagSignature m k) (K1 K2 : BandChildren m d)
    (N M1 M2 : ℝ) (hN1 : N ≤ M1) (hN2 : N ≤ M2)
    (hinc : ∀ l, TaylorSeries.MembersEqBelow N (backgroundIncrement K1 l) (backgroundIncrement K2 l))
    (l : Fin m) :
    TaylorSeries.MembersEqBelow N (rateDifference F K1 M1 l) (rateDifference F K2 M2 l) := by
  induction hdiff : m - l.val using Nat.strong_induction_on generalizing l with
  | _ r ih =>
    rw [rateDifference, rateDifference]
    split_ifs with hfree
    · exact TaylorSeries.MembersEqBelow.refl _ _
    · let X1 : TaylorSeries m (d + 1) :=
        (List.finRange m).attach.flatMap (fun q =>
          if _h : l < q.1 then TaylorSeries.smul (F.coefficient l q.1 : ℂ) (rateDifference F K1 M1 q.1)
          else []) ++ backgroundIncrement K1 l
      let X2 : TaylorSeries m (d + 1) :=
        (List.finRange m).attach.flatMap (fun q =>
          if _h : l < q.1 then TaylorSeries.smul (F.coefficient l q.1 : ℂ) (rateDifference F K2 M2 q.1)
          else []) ++ backgroundIncrement K2 l
      have hlater : TaylorSeries.MembersEqBelow N
          ((List.finRange m).attach.flatMap (fun q =>
            if _h : l < q.1 then TaylorSeries.smul (F.coefficient l q.1 : ℂ) (rateDifference F K1 M1 q.1)
            else []))
          ((List.finRange m).attach.flatMap (fun q =>
            if _h : l < q.1 then TaylorSeries.smul (F.coefficient l q.1 : ℂ) (rateDifference F K2 M2 q.1)
            else [])) := by
        apply TaylorSeries.MembersEqBelow.flatMap
        intro q _
        by_cases hq : l < q.1
        · have hrec : TaylorSeries.MembersEqBelow N
              (rateDifference F K1 M1 q.1) (rateDifference F K2 M2 q.1) :=
            ih (m - q.1.val) (by omega) q.1 rfl
          simpa only [dite_eq_left hq] using hrec.smul (F.coefficient l q.1 : ℂ)
        · simp only [dite_eq_right hq]
          exact TaylorSeries.MembersEqBelow.refl _ _
      have hX : TaylorSeries.MembersEqBelow N X1 X2 := hlater.append (hinc l)
      have hpositive (K : BandChildren m d) (M : ℝ) : TaylorSeries.Positive
          ((List.finRange m).attach.flatMap (fun q =>
            if _h : l < q.1 then TaylorSeries.smul (F.coefficient l q.1 : ℂ) (rateDifference F K M q.1)
            else []) ++ backgroundIncrement K l) := by
        apply TaylorSeries.positive_append
        · apply TaylorSeries.positive_flatMap
          intro q _
          split_ifs
          · exact TaylorSeries.positive_smul _ (rateDifference_positive F K M q.1)
          · exact TaylorSeries.positive_nil
        · exact backgroundIncrement_positive K l
      have hexp := hX.expSubOne hN1 hN2 (hpositive K1 M1) (hpositive K2 M2)
      have hscale : TaylorSeries.LowerBound 0
          ([(0, dependentScale F l)] : TaylorSeries m (d + 1)) := by
        intro p hp
        rcases List.mem_singleton.mp hp with rfl
        exact le_rfl
      exact (TaylorSeries.MembersEqBelow.refl N _).mulTrunc hexp hN1 hN2 hscale hscale
        (TaylorSeries.lowerBound_expSubOne (hpositive K1 M1).lowerBound)
        (TaylorSeries.lowerBound_expSubOne (hpositive K2 M2).lowerBound)

end Hilbert16.ExponentialMonomial
