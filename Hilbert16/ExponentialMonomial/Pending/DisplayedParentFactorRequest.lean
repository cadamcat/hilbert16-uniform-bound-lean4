import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # The base request contains every actual displayed parent factor -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A factor occurring in a displayed label's terms is a factor of the
label's Taylor terms: the root and exponent-path branches are single monomials
without factors. -/
private theorem mem_termFactors_displayedTerms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {γ : Space m}
    {sign : Bool} {j : Fin m} {α : Space j.val} {f : Fin m × Space j.val}
    (hf : f ∈ termFactors (displayedTerms C γ sign j α)) :
    f ∈ termFactors (labelTerms C γ sign j.val (Nat.le_of_lt_succ j.castSucc.isLt) α) := by
  unfold displayedTerms at hf
  split_ifs at hf
  · simp [termFactors, TaylorTerm.monomial] at hf
  · simp [termFactors, TaylorTerm.monomial] at hf
  · exact hf

/-- Each Taylor factor of a selected transition parent has a use on that
parent's band. Source: 04-calculus.tex:46–58,141–158,291–308,315–346. -/
theorem displayedParentFactor_requested {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (τ : TaylorTerm m t.band.val)
    (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (f : Fin m × Space t.band.val) (hf : f ∈ τ.factors) :
    RequestedBackgroundLabel Q t.sign t.band f.2 f.1 := by
  have parent := parent_mem_outputLabels F C γ scaleCoeff R ht
  refine RequestedBackgroundLabel.mono h_src ⟨PacketDomainUse.mk t.sign
    ⟨t.band.castSucc, f.2⟩ (some f.1) t.band PacketRegion.band, ?_, rfl, rfl, rfl, Or.inl rfl⟩
  apply taylorFactorUses_subset_of_label F C γ scaleCoeff scaleRep R parent
  unfold taylorFactorUses
  simp only [Prod.fst, Prod.snd]
  rw [dite_eq_left (show (t.band.castSucc : Fin (m + 1)).val < m from t.band.isLt)]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨f, Finset.mem_toList.mpr
    (mem_termFactors_displayedTerms (mem_termFactors hτ hf)), rfl⟩)

end Hilbert16.ExponentialMonomial
