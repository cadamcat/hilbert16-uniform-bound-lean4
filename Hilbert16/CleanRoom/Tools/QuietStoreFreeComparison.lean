import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.CleanRoom.Tools.RestrictionFreeStore
import Hilbert16.CleanRoom.Tools.RestrictionMatchesFree
/-! # The common real readings after a quiet named store

Source: `04-calculus.tex:223–241,1107–1137`, `05-elimination.tex:870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D}

set_option backward.isDefEq.respectTransparency false in
/-- The extra assigned scalar can restrict either factor of the
product room. The old independent coordinates and old scalar values
still agree near every sufficiently late admitted regime point. -/
theorem MatchesAlongFree.storeRight (h : p.MatchesAlongFree)
    (f : PacketFormula (D.d+1) D.n D.m D.k) (adm : Stage.wellFormed D.slots D.anchors f)
    (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
    (can : Stage.canStore D.slots D.anchors f ok) :
    (p.storeRight f adm ok pos can).MatchesAlongFree := by
  let Y := rightStored f adm ok pos can
  let restriction := Stage.store_restriction D.slots D.anchors f ok D.history.ready can
  intro W
  have compare := h.pullback_free (K := Y.field.core) id
    (fun x hx => restriction.real_subset hx) (fun _ _ => rfl)
    (fun V => ⟨id,strictMono_id,V.ordinary_converges⟩) W
  filter_upwards [compare] with a cmp free
  filter_upwards [Y.field.core.realDomain_open.mem_nhds (W.admissible a),cmp free] with x hx old
  refine ⟨hx,old.2.1,old.2.2.1,?_,?_⟩
  · intro j
    have read := Stage.store_scale D.slots D.anchors f ok can hx
    exact (congrFun read (p.node j)).trans (old.2.2.2.1 j)
  · intro j
    have read := Stage.store_value_castSucc D.slots D.anchors f ok can (p.slot j)
    exact (congrFun read x).trans (old.2.2.2.2 j)

#print axioms MatchesAlongFree.storeRight

end Hilbert16.CleanRoom.Retention
