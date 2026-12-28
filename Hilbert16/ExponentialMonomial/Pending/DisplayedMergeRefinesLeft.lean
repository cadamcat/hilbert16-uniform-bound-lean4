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
theorem displayedMergeRequest_refines_left {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R Q : PacketRequest m n k b)
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q) :
    R.Refines (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) := by
  have hRS := displayedSourceRequest_refines F C γ scaleCoeff scaleRep R
  rcases hRS with
    ⟨hRlabels, hRjoins, hRderivatives, hRuses, hRminimum, hRepsilon,
      hRtransitions, hRnormalizations, hRjet, hRtaylor, hRbackstep,
      hSsmall, hSlarge, hSreq⟩
  rcases hRQ with
    ⟨hSlabels, hSjoins, hSderivatives, hSuses, hSminimum, hSepsilon,
      hStransitions, hSnormalizations, hSjet, hStaylor, hSbackstep,
      hQsmall, hQlarge, hQreq⟩
  refine ⟨?_, hSjoins, hRderivatives, hRuses, hSminimum, hSepsilon,
    ?_, hSnormalizations, hSjet, hStaylor, hSbackstep, ?_, ?_, fun U h => hQreq U (hSreq U h)⟩
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · intro t ht
    exact ht
  · exact hQsmall.trans hSsmall
  · exact hQlarge.trans hSlarge

end Hilbert16.ExponentialMonomial
