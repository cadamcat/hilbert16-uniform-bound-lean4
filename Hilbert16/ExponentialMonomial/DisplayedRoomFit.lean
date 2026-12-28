import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.PreparationRoomFitOfItems
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceNewItemDomains
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceNewLabels
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # The room-fit sidecar of the displayed preparation

The displayed core lists, item by item, the base domains of the base items its preparation generates
(DisplayedItems.lean), so a later request whose room fits it on the displayed core has a preparation
that fits on the base core.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {m n k : ℕ} {b : Space n}

/-- The displayed preparation has the room-fit sidecar of the displayed core over the original core.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,315–354. -/
theorem displayedPrepare_roomFit {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    PreparationRoomFit C (displayedCore F C γ scaleCoeff scaleRep)
      (displayedSourceRequest F C γ scaleCoeff scaleRep) :=
  preparationRoomFit_of_itemDomains _
    (fun _ _ h => displayedSourceRequest_mono F C γ scaleCoeff scaleRep h)
    (displayedSource_newLabels F C γ scaleCoeff scaleRep)
    (fun _ _ _ _ hU _ hR' => absurd hU hR')
    (displayedSource_newItemDomains F C γ scaleCoeff scaleRep)

end Hilbert16.ExponentialMonomial
