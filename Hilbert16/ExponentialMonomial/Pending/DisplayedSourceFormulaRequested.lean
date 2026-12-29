import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceFormulaScope
import Hilbert16.ExponentialMonomial.Pending.DisplayedTermsLabelTerms
/-! # Every atom of a displayed source formula is an original requested source -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Each source atom of a displayed occurrence is requested on the original
source, with the factor token supplied by that occurrence.
Source: 04-calculus.tex:95–109,315–354,407–452. -/
theorem sourceDisplayedFormula_requested_of_occurrence {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (sign : Bool) (band : Fin m) (α : Space band.val)
    (requested : (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).RequestedMainLabel
      sign ⟨band.castSucc, α⟩) :
    ∀ a ∈ (sourceDisplayedFormula C γ sign band α).atoms,
      RequestedSourceObject Q sign band a := by
  intro a ha
  rcases (sourceTaylorSeriesFormula_scope C sign band (displayedTerms C γ sign band α)).2 a ha
      with ⟨l, rfl⟩ | ⟨l, β, factor, rfl⟩
  · exact Or.inr (Or.inl ⟨l, rfl⟩)
  · exact Or.inr (Or.inr ⟨l, β, rfl, RequestedBackgroundLabel.mono h_src
      (displayedFactor_requested_of_occurrence F C γ scaleCoeff scaleRep requested (Or.inl factor))⟩)

end Hilbert16.ExponentialMonomial
