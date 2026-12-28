import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceNewItemDomains
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Domains of newly generated displayed room uses

Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,315–354.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {b : Space n}

/-- The cut ball of a newly generated room use is listed by its caller item. -/
theorem displayedRoomUse_newItemDomain (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (K L : PacketRequest m n k b) {u : PacketDomainUse m}
    (hu : u ∈ displayedRoomUses F C γ scaleCoeff L)
    (hnew : u ∉ displayedRoomUses F C γ scaleCoeff K) :
    PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep) K L
      (displayedUseBall F C γ scaleCoeff scaleRep u) := by
  rcases List.mem_append.mp hu with source | label
  · exact displayedSourceUse_factorDomain_newItemDomain F C γ scaleCoeff scaleRep source
      (fun old => hnew (List.mem_append_left _ old))
      (List.mem_append_right _ (List.mem_singleton_self _))
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp label
    apply displayedOutputLabel_newItemDomain F C γ scaleCoeff scaleRep (Finset.mem_toList.mp hx)
    · exact fun old => hnew (List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr old)))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

#print axioms displayedRoomUse_newItemDomain

end Hilbert16.ExponentialMonomial
