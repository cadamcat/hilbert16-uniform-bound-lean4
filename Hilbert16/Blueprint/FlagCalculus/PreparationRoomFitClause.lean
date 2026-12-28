import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # The room-fit clause of a preparation

The clause that every prepared and loose evaluation map carries for its preparation: a
preparation is monotone in the request, and it transfers the room guard of the output core to the
source core on the prepared later request.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77,300–301. -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A preparation `prep` of requests of `Q` into requests of `C` is monotone in the request
(`prepare_refines`), and transfers the room guard: when a later request `R'` refines `R`, and the
room of a request `O` refined by the preparation of `R` fits `R'` on `Q` over the items of `R`
(`OrdinaryRoomFits Q (R.overlay O) R'`: the labels, uses and transitions of `R`, the room and the
requirements of `O`), the room of `O` fits the preparation of `R'` on `C`. For an overlay with
source requests `src`, the premise at a history request `K` is the composite of the fit given to
the overlay's families at the working request `(src K).overlay O` and the fit of the items that
`src K` adds beyond `K` (`SourceRoomFit`); it is that given fit itself only when `src` adds no
items. At `R` itself it follows from `OrdinaryRoomFits Q R R'` (`OrdinaryRoomFits.overlay_of_refines`: the room of
`O` is smaller, its requirements contain those of `R`). The two clauses compose along composite
preparations: apply the inner clause at `O := prep₂ R` and the outer one at `O`.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77,300–301. -/
structure PreparationRoomFit (C Q : PacketCore Tag F n b)
    (prep : PacketRequest m n k b → PacketRequest m n k b) : Prop where
  prepare_refines : ∀ R R' : PacketRequest m n k b, R.Refines R' → (prep R).Refines (prep R')
  prepare_roomFits : ∀ R R' O : PacketRequest m n k b, R.Refines R' →
    OrdinaryRoomFits Q (R.overlay O) R' → (prep R).Refines O → OrdinaryRoomFits C O (prep R')

end Hilbert16.Blueprint
