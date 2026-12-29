import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceRealization
import Hilbert16.ExponentialMonomial.DisplayedSourcePoints
import Hilbert16.ExponentialMonomial.Pending.PointTaylorRoom
/-! # Actual point data from the original requested factor domains -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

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

end Hilbert16.ExponentialMonomial
