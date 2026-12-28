import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourcePoints
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.PointTaylorRoom
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceRealization
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Actual point data from the original requested factor domains -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Monomial branches have no factors. In the other branch the original
label's taylorFactorUses_subset_of_label and displayedTaylorFactors_evaluated
supply every factor domain at z. Apply exists_pointTaylorRoom and then
exists_taylorSourceRealization to that exact room. Make these choices before
selecting any coefficient; no new domain or requested atom is introduced.
Source: 04-calculus.tex:95–109,315–354,407–452. -/
theorem displayedSourcePointData_exists {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (sign : Bool) (band : Fin m) (alpha : Space band.val)
    (hlabel : (sign, ⟨band.castSucc, alpha⟩) ∈
      (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q).labels)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign band).belowSide)
    (cover : T.CoverAt E.domain E.backgroundRawDomain z) :
    Nonempty (DisplayedSourcePointData E gamma sign band alpha z) := by
  have hmerge : (sign, ⟨band.castSucc, alpha⟩) ∈
      displayedOutputLabels F C gamma scaleCoeff R := hlabel
  have hfac : ∀ f ∈ termFactors (displayedTerms C gamma sign band alpha),
      z ∈ E.backgroundRawDomain f.1 sign ⟨band.castSucc, f.2⟩ := by
    intro f hf
    unfold displayedTerms at hf
    split_ifs at hf
    · simp [termFactors, TaylorTerm.monomial] at hf
    · simp [termFactors, TaylorTerm.monomial] at hf
    · exact displayedTaylorFactors_evaluated F C gamma scaleCoeff scaleRep h_src E sign band alpha
        (taylorFactorUses_subset_of_label F C gamma scaleCoeff scaleRep R hmerge) cover hz f hf
  obtain ⟨S, hS_mem, hS_lift⟩ :=
    exists_pointTaylorRoom E sign band (displayedTerms C gamma sign band alpha) hz.1 hfac
  obtain ⟨real⟩ := exists_taylorSourceRealization S
  exact ⟨{ room := S, input_mem := hS_mem, same_lift := hS_lift, realization := real }⟩

/-- The selected displayed raw has point data from factors evaluated on the
actual occurrence's owner and region. Source: 04-calculus.tex:95–109,315–354,407–452. -/
theorem displayedSourcePointData_of_occurrence {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (sign : Bool) (band : Fin m) (α : Space band.val)
    {z : ℂ}
    (main : T.MainDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)
      sign ⟨band.castSucc, α⟩ z)
    (cover : T.CoverAt E.domain E.backgroundRawDomain z) :
    Nonempty (DisplayedSourcePointData E γ sign band α z) := by
  have below := displayed_demand_below F main
  have factor : ∀ f ∈ termFactors (displayedTerms C γ sign band α),
      z ∈ E.backgroundRawDomain f.1 sign ⟨band.castSucc, f.2⟩ := by
    intro f hf
    obtain ⟨u, asked, side, node, label, own, point⟩ :=
      displayed_background_at_occurrence F C γ scaleCoeff scaleRep h_src
        (fun _ _ _ => Set.Subset.rfl) main (Or.inl hf)
    have occurs := cover.2 u asked f.1 node own point
    simpa only [side, label] using occurs
  obtain ⟨S, hmem, hlift⟩ :=
    exists_pointTaylorRoom E sign band (displayedTerms C γ sign band α) below.1 factor
  obtain ⟨realization⟩ := exists_taylorSourceRealization S
  exact ⟨{ room := S, input_mem := hmem, same_lift := hlift, realization := realization }⟩

#print axioms displayedSourcePointData_of_occurrence

end Hilbert16.ExponentialMonomial
