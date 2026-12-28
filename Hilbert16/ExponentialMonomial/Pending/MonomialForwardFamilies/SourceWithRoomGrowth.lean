import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.PacketCalculus.FormalRateTranslation
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Replacing a caller room by a prepared refinement's room preserves its growth extension.
Proof sketch: all source item lists and their finite minimum radius read no
ordinary room, so are unchanged by `withRoom`. Each box of `Q` is inside the
old prepared box by `hRQ.refines`, hence inside its cut ball. The new prepared
box intersects that same ball with the box of `Q`, so contains the box of `Q`.
All other refinement fields and all numerical equalities are those of `hRQ`.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77,299–306. -/
theorem displayedSourceRequest_withRoom_growthExtension
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R Q : PacketRequest m n k b)
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).GrowthExtension Q) :
    (displayedSourceRequest F C γ scaleCoeff scaleRep (R.withRoom Q.ordinary)).GrowthExtension Q := by
  refine ⟨?_, hRQ.retainedJoins, hRQ.derivatives, hRQ.maximumJoinEpsilon, hRQ.normalizations,
    hRQ.jetOrder, hRQ.taylorOrder, hRQ.backstep, hRQ.angularBufferPowers,
    hRQ.safeIntervalLength, hRQ.collarWindowConstant⟩
  rcases hRQ.refines with
    ⟨hlabels, hjoins, hderiv, huses, hweight, heps, htrans, hnorm, hjet, hTaylor, hback, hsmall,
      hlarge, hreq⟩
  refine ⟨hlabels, hjoins, hderiv, huses, hweight, heps, htrans, hnorm, hjet, hTaylor, hback, ?_,
    ?_, hreq⟩
  · have hcut :
        (displayedSourceRequest F C γ scaleCoeff scaleRep R).ordinary.smaller =
          R.ordinary.smaller ∩
            Metric.ball (fun j => (b j : ℂ))
              (displayedRequestRadius F C γ scaleCoeff scaleRep R) := rfl
    have hcut' :
        (displayedSourceRequest F C γ scaleCoeff scaleRep (R.withRoom Q.ordinary)).ordinary.smaller =
          Q.ordinary.smaller ∩
            Metric.ball (fun j => (b j : ℂ))
              (displayedRequestRadius F C γ scaleCoeff scaleRep (R.withRoom Q.ordinary)) := rfl
    rw [hcut']
    refine Set.subset_inter Set.Subset.rfl ?_
    intro z hz
    have hzOld : z ∈ (displayedSourceRequest F C γ scaleCoeff scaleRep R).ordinary.smaller :=
      hsmall hz
    rw [hcut] at hzOld
    exact hzOld.2
  · have hcut :
        (displayedSourceRequest F C γ scaleCoeff scaleRep R).ordinary.larger =
          R.ordinary.larger ∩
            Metric.ball (fun j => (b j : ℂ))
              (2 * displayedRequestRadius F C γ scaleCoeff scaleRep R) := rfl
    have hcut' :
        (displayedSourceRequest F C γ scaleCoeff scaleRep (R.withRoom Q.ordinary)).ordinary.larger =
          Q.ordinary.larger ∩
            Metric.ball (fun j => (b j : ℂ))
              (2 * displayedRequestRadius F C γ scaleCoeff scaleRep (R.withRoom Q.ordinary)) := rfl
    rw [hcut']
    refine Set.subset_inter Set.Subset.rfl ?_
    intro z hz
    have hzOld : z ∈ (displayedSourceRequest F C γ scaleCoeff scaleRep R).ordinary.larger :=
      hlarge hz
    rw [hcut] at hzOld
    exact hzOld.2

end Hilbert16.ExponentialMonomial
