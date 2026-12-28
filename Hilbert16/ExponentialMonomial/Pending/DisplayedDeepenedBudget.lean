import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # The deepened transition retains the original budget -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/- The max fold in displayedTransitionDepth starts at zero, so its value is
nonnegative. Thus the depth is at least two. Combine this with budget ≤ max
0 budget and unfold the budget projection of displayedDeepened. -/

/-- `foldr max 0` starts at zero, so the fold stays nonnegative. -/
private theorem foldr_max_zero_nonneg (l : List ℝ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons _ l ih =>
    simp only [List.foldr_cons]
    exact le_max_of_le_right ih

/-- A deepened transition has strictly more than its original budget.
Source: 04-calculus.tex:292–306. -/
theorem displayedDeepened_budget_gt {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (γ : Space m) (t : TransitionRequest m) :
    t.budget < (displayedDeepened C γ t).budget := by
  show t.budget < max 0 t.budget + displayedTransitionDepth C γ t
  have hfold :
      0 ≤ ((displayedTerms C γ t.sign t.band t.prefixValues).map
        (coreKidShift C t.sign t.band.val t.band.isLt)).foldr max 0 :=
    foldr_max_zero_nonneg _
  unfold displayedTransitionDepth
  have hbudget : t.budget ≤ max 0 t.budget := le_max_right _ _
  linarith

/-- A deepened transition has at least its original budget. -/
theorem displayedDeepened_budget_ge {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (γ : Space m) (t : TransitionRequest m) :
    t.budget ≤ (displayedDeepened C γ t).budget :=
  (displayedDeepened_budget_gt C γ t).le

end Hilbert16.ExponentialMonomial
