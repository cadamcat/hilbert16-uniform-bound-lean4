import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Factor demand below its single source preparation -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The source preparation contains the caller's uses and the factors of its
labels. Use `displayedSourceRequest_refines` for the unchanged fields and
`taylorFactorUses_subset_of_label` for the appended uses. The source room is
inside the caller's room; derivative words and numerical controls are copied.
Source: 04-calculus.tex:299–306,315–354. -/
theorem displayedFactorDemand_growthExtension_source
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (L : PacketRequest m n k b) :
    (displayedFactorDemand C γ L).GrowthExtension
      (displayedSourceRequest F C γ scaleCoeff scaleRep L) := by
  have href := displayedSourceRequest_refines F C γ scaleCoeff scaleRep L
  have hctrl := displayedSourceRequest_controlsSame F C γ scaleCoeff scaleRep L
  obtain ⟨hlabels, hjoins, hderivs, huses, hside, heps, htrans, hnorms, hjet, htaylor, hback,
      hsmall, hlarge, hreq⟩ := href
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
  · exact hlabels
  · exact hjoins
  · exact hderivs
  · intro u hu
    simp only [displayedFactorDemand] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact huses u hu
    · rcases List.mem_append.mp hu with label | occurrence
      · obtain ⟨p, hp, used⟩ := List.mem_flatMap.mp label
        have announced : p ∈ displayedOutputLabels F C γ scaleCoeff L :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_toList.mp hp))
        exact taylorFactorUses_subset_of_label F C γ scaleCoeff scaleRep L announced u used
      · obtain ⟨v, hv, used⟩ := List.mem_flatMap.mp occurrence
        have main : v.backgroundNode = none := by
          by_contra hb
          simp [taylorFactorUsesAt, hb] at used
        exact taylorFactorUses_subset_of_use F C γ scaleCoeff scaleRep L (huses v hv) main u used
  · exact hside
  · exact heps
  · exact htrans
  · exact hnorms
  · exact hjet
  · exact htaylor
  · exact hback
  · exact hsmall
  · exact hlarge
  · exact hreq
  · exact hctrl.retainedJoins
  · exact hderivs
  · exact hctrl.maximumJoinEpsilon
  · exact hctrl.normalizations
  · exact hctrl.jetOrder
  · exact hctrl.taylorOrder
  · exact hctrl.backstep
  · exact hctrl.angularBufferPowers
  · exact hctrl.safeIntervalLength
  · exact hctrl.collarWindowConstant

#print axioms displayedFactorDemand_growthExtension_source

end Hilbert16.ExponentialMonomial
