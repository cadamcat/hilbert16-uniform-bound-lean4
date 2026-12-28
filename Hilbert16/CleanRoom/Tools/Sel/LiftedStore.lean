import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedStore
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # Extending the ordered lift by a stored expression, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:48–58,254–269,283–317,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order accuracy pw cnt t : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {ρ : ℕ → ℝ} {time : ℕ → ℕ} {dim : I.k = O.k}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem liftedThroughSel.store (prevTime : ℕ → ℕ)
    {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
    {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}
    (H : StageHistory source YW BW) {V : Segment X I H.endpoint}
    (prev : R.liftedThroughSel fr V dim prevTime ρ pw order accuracy t)
    (pos : ∀ᶠ i in atTop, 0 < V.hitScale ρ i)
    (f : PacketFormula (dW + 1) NW MW KW) (adm : Stage.wellFormed YW BW f)
    (ok : (H.packet f).isSome) (positive : ((H.packet f).get ok).Positive)
    (can : Stage.canStore YW BW f ok) :
    let S := H.storeSegment f adm ok positive can
    R.liftedThroughSel fr (V.extend S) dim
      (prevTime ∘ H.endpoint.indexAt (H.absorb f adm ok positive can).endpoint S.earlier)
      ρ pw order accuracy t := by
  let S := H.storeSegment f adm ok positive can
  refine prev.extend_empty S rfl ?_ (H.absorb_anchorsKept f adm ok positive can S.earlier)
    (Endpoint.one_step_length (H.absorb_instructions f adm ok positive can)).le pos ?_ ?_
  · intro j c hc
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hc)
    trivial
  · intro _ j _
    refine ⟨j, rfl, fun x => ?_⟩
    rw [Segment.atStart, H.absorb_inputAt f adm ok positive can S.earlier]
    rfl
  · exact S.uncut_of_changes fun c hc => by
      obtain rfl := List.mem_singleton.mp hc
      exact fun h => h

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.liftedThroughSel.store
