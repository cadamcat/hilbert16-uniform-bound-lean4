import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CoarseIdentity
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEmbedding
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.PrimitiveFloorRoom
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The permitted floor at a starting endpoint

Read the two embeddings, all the old samples and every
added argument on the primitive history itself. No additional
selection of a field is needed.
Source: `04-calculus.tex:1107–1125`, `05-elimination.tex:593–605,687–705`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I : Endpoint source}
  {R : FloorPlan I} {s u t : ℕ → ℕ}

set_option maxHeartbeats 1300000 in
private theorem at_first {E : Endpoint source} (first : E = I)
    {N d : ℕ} {c : Space N}
    {Z : Fin (d + 1) → RealPacketField U R.extension.signature N c}
    {D : PacketRegimeWitness (Z 0).core} (H : StageHistory source Z D)
    (g : Retention E H.endpoint)
    (size : N - E.n = R.extension.ordinaryCount - I.n)
    (prim : g.Primitive s)
    (node : HEq g.node R.extension.oldNode) (free : HEq g.free R.free)
    (rows : R.primitiveRows (Z 0).core (size ▸ Nat.sub_le N E.n))
    (hu : StrictMono u) (ht : StrictMono t)
    (clock : ∀ a, H.endpoint.index (t a) = I.index (R.extension.subsequence (u a)))
    (small : ∀ a (j : Fin N), j ∉ range g.ordinary →
      ∀ l : Fin R.extension.ordinaryCount, j.val = l.val →
        H.endpoint.field.ordinaryInput (D.point (t a)) j = R.extension.flag.ordinary (u a) l)
    (large : ∀ a j, j ∉ range g.free →
      H.endpoint.field.freeInput (D.point (t a)) j =
        R.extension.flag.sequence.scale (u a) (R.extension.signature.freeNode j))
    (room : R.addedRoom (Z 0).core.freeDomain u) :
    R.initialRoom := by
  subst E
  have count : I.d = d := prim.count
  subst d
  have shape : N = R.extension.ordinaryCount := R.passive_limit g size
  subst N
  obtain ⟨ord,limit⟩ := R.same_ordinary H g prim.2.2.1
  subst c
  exact primitive_room prim (eq_of_heq node) (eq_of_heq free) ord
    rows hu ht clock (fun a j h => small a j h j rfl) large room

theorem Permitted.at_start (h : R.Permitted (Segment.identity I) [])
    (empty : I.path = []) : R.initialRoom := by
  obtain ⟨_,_,_,_,_,_,H,g,s,size,initial,nodes,free,rows,u,v,t,hu,_,ht,_,points,_,room⟩ := h
  have first : I.first = I := by rw [Endpoint.first,empty]
  refine at_first first H g size initial nodes free rows hu ht
    (fun a => (points a).2.2.1.trans (points a).1.symm)
    (fun a => (points a).2.2.2.1) (fun a => (points a).2.2.2.2) room

#print axioms Permitted.at_start

end Hilbert16.CleanRoom.FloorPlan
