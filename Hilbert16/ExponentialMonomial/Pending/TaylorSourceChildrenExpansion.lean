import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.Pending.TaylorPrefixExpansionRegroup
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Finite Taylor expansions at the actual source truncation -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- The finite formal expansion, at the literal source cutoff, has precisely
the original source children and their formal Taylor coefficients. Apply
prefixExpansion_value_eq_children at that cutoff. Identify its indexing
finset with sourcePrefixTruncation.terms by exact_terms; displayedPacketTree
is taylorTree and therefore has the same taylorChildren. Keep strict cutoff
membership and all multiplicities in the evaluated child coefficients.
Source: 04-calculus.tex:101–127,245–277,291–308,337–346. -/
theorem prefixExpansion_value_eq_sourceChildren {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (t : TransitionRequest m) (v : TermValuation m (t.band.val + 1)) (Z : ℂ) :
    TaylorSeries.value v Z (prefixExpansion C γ t.sign t.band t.prefixValues
      (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
        t.sign t.band t.prefixValues t.budget).cutoff) =
      ∑ a ∈ (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
        t.sign t.band t.prefixValues t.budget).terms,
        TaylorSeries.weight Z a *
          ((childTermsAt C γ t.sign t.band t.prefixValues a).map fun τ => τ.value v).sum := by
  classical
  set tree := displayedPacketTree F C γ scaleCoeff
  set trunc := sourcePrefixTruncation tree t.sign t.band t.prefixValues t.budget
  have hchildren :
      tree.children t.sign t.band t.prefixValues =
        taylorChildren C γ t.sign t.band t.prefixValues := by
    unfold tree displayedPacketTree taylorTree
    rfl
  rw [prefixExpansion_value_eq_children]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  constructor
  · intro ha
    rcases Finset.mem_filter.mp ha with ⟨hfin, hlt⟩
    rcases (Set.Finite.mem_toFinset _).mp hfin with ⟨hchild, _⟩
    exact (trunc.exact_terms a).mpr ⟨hchildren.symm ▸ hchild, hlt⟩
  · intro ha
    rcases (trunc.exact_terms a).mp ha with ⟨hchild, hlt⟩
    refine Finset.mem_filter.mpr ⟨?_, hlt⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨hchildren ▸ hchild, le_of_lt hlt⟩

end Hilbert16.ExponentialMonomial
