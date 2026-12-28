import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NewLabelDomains
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceNewItemDomains
import Hilbert16.ExponentialMonomial.Pending.DisplayedUseOrigins
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.Retest.FormalArray
/-! # New terminal labels of the displayed preparation come from new items

Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,315–354.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {b : Space n}
  (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))

/-- A terminal label that the displayed preparation of a later request uses beyond that of the earlier
one has its base coefficient domain listed for an item the later request adds.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,315–354. -/
theorem displayedSource_newLabels :
    ∀ R R' : PacketRequest m n k b, R.Refines R' →
      ∀ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m),
        PacketRequest.NewLabel C (displayedSourceRequest F C γ scaleCoeff scaleRep R)
            (displayedSourceRequest F C γ scaleCoeff scaleRep R') sign α →
          PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep) R R'
            (C.coefficient sign (α.terminalExponent hα)).domain := by
  intro R R' _ sign α hα hNew
  rcases PacketRequest.newLabel_domain_mem C hα hNew with
    ⟨y, hy, hynew, domain⟩ | ⟨u, hu, hunew, domain⟩ | ⟨t, ht, htnew, domain⟩
  · have terminal : y.2.1 = Fin.last m := by
      by_contra depth
      simpa [PacketRequest.labelTerminalDomains, depth] using domain
    obtain ⟨x, hx, hxnew, rfl | factor⟩ := displayedSourceLabel_origin F C γ scaleCoeff hy hynew
    · apply displayedOutputLabel_newItemDomain F C γ scaleCoeff scaleRep hx hxnew
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ domain))))
    · have hdepth := (displayedNativeFactorLabels_sameBand C γ factor).2
      have hxterm : x.2.1 = Fin.last m := hdepth ▸ terminal
      simpa [displayedNativeFactorLabels, hxterm] using factor
  · have base : (C.coefficient sign (α.terminalExponent hα)).domain ∈
        displayedFactorUseDomains F C γ scaleCoeff scaleRep u :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ domain))
    rcases displayedSourceUse_origin F C γ scaleCoeff hu hunew with main | labels | occurrences
    · exact displayedMainUse_newItemDomain F C γ scaleCoeff scaleRep R R' main.1 main.2
        (List.mem_append_left _ base)
    · obtain ⟨x, hx, hxnew, factor⟩ := labels
      apply displayedOutputLabel_newItemDomain F C γ scaleCoeff scaleRep hx hxnew
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨u, factor, base⟩)))
    · obtain ⟨v, hv, hvnew, factor⟩ := occurrences
      exact displayedMainUse_newItemDomain F C γ scaleCoeff scaleRep R R' hv hvnew
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, factor, base⟩)))
  · exact displayedSourceTransition_newItemDomain F C γ scaleCoeff scaleRep ht htnew
      (List.mem_append_left _ (List.mem_append_left _ domain))

#print axioms displayedSource_newLabels

end Hilbert16.ExponentialMonomial
