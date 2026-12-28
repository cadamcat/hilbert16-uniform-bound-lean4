import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Refinement of displayed output demands -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Set

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {m n k : ℕ} {b : Space n}

/- Source: 04-calculus.tex:59–63,101–109,315–354.
Unpack source-request refinement and copy all numeric/ordinary fields from Q.
For derivative words use the output/source-request inclusion, rather than
reflexivity with Q's larger word list. Keep the original label/use/transition argument. -/
theorem displayedMergeRequest_refines_right {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R Q : PacketRequest m n k b)
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q) :
    (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).Refines Q := by
  have hRS : R.Refines (displayedSourceRequest F C γ scaleCoeff scaleRep R) :=
    displayedSourceRequest_refines F C γ scaleCoeff scaleRep R
  have ht := hRS.2.2.2.2.2.2.1
  rcases hRQ with ⟨hl', _, hd', hu', _, _, ht', _, _, _, _, _, _⟩
  exact ⟨(displayedOutputLabels_subset_sourceLabels F C γ scaleCoeff R).trans hl', Subset.rfl, hd', hu', le_rfl, fun _ => le_rfl,
    fun t h => ht' t (ht t h), Subset.rfl, le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl,
    fun _ h => h⟩

end Hilbert16.ExponentialMonomial
