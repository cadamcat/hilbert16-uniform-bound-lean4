import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Extra source depth for each actual displayed Taylor term -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/-- The finite request supplies one full unit beyond every term's child depth.
The fold of max bounds every mapped coreKidShift. Unfold displayedTransitionDepth
and use the actual membership hτ; cancellation gives the displayed inequality.
This uses the fixed source cutoff max 0 budget + 1, without rounding a child
exponent or equating the minima of two different finite truncations.
Source: 04-calculus.tex:291–308,315–346. -/
theorem displayedTerm_sourceDepth {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (γ : Space m) (t : TransitionRequest m)
    (τ : TaylorTerm m t.band.val)
    (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues) :
    max 0 t.budget + 1 + coreKidShift C t.sign t.band.val t.band.isLt τ + 1 ≤
      max 0 t.budget + displayedTransitionDepth C γ t := by
  have hshift :
      coreKidShift C t.sign t.band.val t.band.isLt τ ≤
        ((displayedTerms C γ t.sign t.band t.prefixValues).map
          (coreKidShift C t.sign t.band.val t.band.isLt)).foldr max 0 := by
    apply List.le_max_of_le' _ ?_ le_rfl
    exact List.mem_map.mpr ⟨τ, hτ, rfl⟩
  unfold displayedTransitionDepth
  linarith

end Hilbert16.ExponentialMonomial
