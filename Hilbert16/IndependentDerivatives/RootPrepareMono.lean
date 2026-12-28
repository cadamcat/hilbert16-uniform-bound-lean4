import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.GuardedPartMono
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.OwningSymbols.Pending.UnionReqMono
import Hilbert16.OwningSymbols.Tails
/-!
# The preparation by a root tail is monotone

The `prepare_refines` clause of a room-fit sidecar of the derivative map
(Blueprint/FlagCalculus/PreparedRoomFit.lean): the preparation of a later request refines the
preparation of an earlier one. Source: 03-separation.tex:91–112; 04-calculus.tex:95–127.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The preparation of a request by a root tail is monotone in the request.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–127. -/
theorem rootPrepare_mono {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g)
    {L R : PacketRequest m n k b} (h : L.Refines R) :
    (rootPrepare hm T L).Refines (rootPrepare hm T R) :=
  unionReq_mono h (T.demand_mono _ _ _ _ (guardedPart_mono h))

end Hilbert16.IndependentDerivatives
