import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRoomFit
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceCutIdle
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.RoomCut
import Hilbert16.Retest.FormalArray
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The two boxes of a fitted later request are unchanged by its source cut.
Proof sketch: apply `displayedSource_cutIdle` with `V,W` the later larger and
smaller boxes; its guard is `hfit.2.2`. By `hroom` and refinement each later
box lies in the corresponding old source box. This gives the reverse
inclusion for the new cut, and intersection projection gives the forward
inclusion. Use set antisymmetry for each box.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77,299–306. -/
theorem displayedSourceBoxes_of_extension
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R R' : PacketRequest m n k b)
    (hroom :
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).ordinary.smaller = R.ordinary.smaller ∧
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).ordinary.larger = R.ordinary.larger)
    (href : R.Refines R')
    (hfit : OrdinaryRoomFits (displayedCore F C γ scaleCoeff scaleRep)
      (R.withRoom R'.ordinary) R') :
    (displayedSourceRequest F C γ scaleCoeff scaleRep R').ordinary.smaller = R'.ordinary.smaller ∧
    (displayedSourceRequest F C γ scaleCoeff scaleRep R').ordinary.larger = R'.ordinary.larger := by
  have hWV : R'.ordinary.smaller ⊆ R'.ordinary.larger :=
    fun _ hx => R'.ordinary.closure_inside (subset_closure hx)
  have hcut := displayedSource_cutIdle F C γ scaleCoeff scaleRep R R' href
    R'.ordinary.larger R'.ordinary.smaller Set.Subset.rfl Set.Subset.rfl hWV
    (fun U hU => hfit.2.2 U hU)
  rcases href with ⟨_, _, _, _, _, _, _, _, _, _, _, hsmall, hlarge, _⟩
  constructor
  · apply Set.Subset.antisymm
    · exact Set.inter_subset_left
    · intro x hx
      apply hcut.2
      exact ⟨by rw [hroom.1]; exact hsmall hx, hx⟩
  · apply Set.Subset.antisymm
    · exact Set.inter_subset_left
    · intro x hx
      apply hcut.1
      exact ⟨by rw [hroom.2]; exact hlarge hx, hx⟩

end Hilbert16.ExponentialMonomial
