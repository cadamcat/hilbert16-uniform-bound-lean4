import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NewItemDomainAnti
import Hilbert16.Blueprint.Pending.NewLabelAnti
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # Room fit of the identity preparation -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `prepare_refines` is the hypothesis itself. For `prepare_roomFits`, take
`h : OrdinaryRoomFits C (R.overlay O) R'` and `hRO : R.Refines O`; prove the three conjuncts of
`OrdinaryRoomFits C O R'` (Blueprint/PacketData.lean, `OrdinaryRoomFits`). The overlay `R.overlay O`
is `O` with the labels, uses, transitions and derivative words of `R` (`PacketRequest.overlay`,
FlagCalculus/OverlayRequests.lean), so its larger box and its requirement list are those of `O`.
(1) A new label of `R'` over `O` is one over `R` (`PacketRequest.NewLabel_anti C hRO`), and the new
labels over `R.overlay O` are those over `R` (`NewLabel` reads only the items of the earlier request:
unfold and `simp [PacketRequest.overlay]`); apply the first conjunct of `h`. (2) The requirements
conjunct of `h` is that of `O` (same list, same larger box). (3) A new item domain of `R'` over `O`
is one over `R` (`PacketRequest.NewItemDomain_anti C hRO`), equal to one over `R.overlay O` as in (1);
apply the third conjunct of `h`.
source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77,280–304.
constants: none. -/
/-- The identity preparation has the room-fit clause: a room fitted on the overlay of an earlier
request on a refining request fits the later request at the refining request.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77,280–304. -/
theorem PreparationRoomFit.identity (C : PacketCore Tag F n b) :
    PreparationRoomFit (m := m) (k := k) C C id := by
  refine ⟨?_, ?_⟩
  · intro R R' hRR'
    simpa using hRR'
  · intro R R' O hRR' hfit hRO
    unfold OrdinaryRoomFits at hfit ⊢
    obtain ⟨hlabel, hreq, hitem⟩ := hfit
    refine ⟨?_, ?_, ?_⟩
    · intro sign α hα hnew
      have hnewR : PacketRequest.NewLabel C R R' sign α :=
        PacketRequest.NewLabel_anti C hRO hnew
      have hnewOverlay : PacketRequest.NewLabel C (R.overlay O) R' sign α := by
        change PacketRequest.NewLabel C R R' sign α
        exact hnewR
      exact hlabel sign α hα hnewOverlay
    · intro U hU hUnot
      have hUnotO : U ∉ O.ordinaryDomainRequirements := by
        simpa [PacketRequest.overlay] using hUnot
      exact hreq U hU hUnotO
    · intro U hnew
      have hnewR : PacketRequest.NewItemDomain C R R' U :=
        PacketRequest.NewItemDomain_anti C hRO hnew
      have hnewOverlay : PacketRequest.NewItemDomain C (R.overlay O) R' U := by
        change PacketRequest.NewItemDomain C R R' U
        exact hnewR
      exact hitem U hnewOverlay

end Hilbert16.Blueprint
