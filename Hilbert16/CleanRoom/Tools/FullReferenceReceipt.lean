import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.MatchedFloorRestriction
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # A primitive receipt on the entire selected extension sequence

Restrict a permitted flag to its own matched reference subsequence.
The primitive chart then has the same added inputs and power room at
every selected reference, so a later further selection can use its
actual primitive anchor clock. Source: `05-elimination.tex:636–649,1009–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I V : Endpoint source}

/-- The permission uses every reference of this restricted plan.
Its primitive anchor sequence is explicitly retained. -/
def FullReferenceReceipt (R : FloorPlan I) (B : Segment X I V) (v : ℕ → ℕ) : Prop :=
  let S := R.extension
  ∃ (U : Type) (N d : ℕ) (c : Space N)
    (Z : Fin (d+1) → RealPacketField U S.signature N c)
    (D : PacketRegimeWitness (Z 0).core) (H : StageHistory source Z D),
    let Y := H.endpoint
    ∃ (g : Retention V.first Y) (s : ℕ → ℕ) (size : N-V.first.n = S.ordinaryCount-I.n),
      g.Primitive s ∧ HEq g.node S.oldNode ∧ HEq g.free R.free ∧
      R.primitiveRows (Z 0).core (size ▸ Nat.sub_le N V.first.n) ∧
      ∃ (t : ℕ → ℕ), StrictMono t ∧
        (∀ a, I.index (S.subsequence a) = V.index (v a) ∧
          S.subsequence a = I.indexAt V B.earlier (v a) ∧
          Y.index (t a) = V.index (v a) ∧
          (∀ j : Fin Y.n, j ∉ range g.ordinary →
            ∀ l : Fin S.ordinaryCount, j.val = l.val →
              Y.field.ordinaryInput (Y.anchors.point (t a)) j = S.flag.ordinary a l) ∧
          ∀ j : Fin S.freeCount, j ∉ range g.free →
            Y.field.freeInput (Y.anchors.point (t a)) j = S.flag.sequence.scale a (S.signature.freeNode j)) ∧
        correctedAt (V := V) g v t ∧ R.addedRoom (Z 0).core.freeDomain id

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The primitive witness is retained when the plan is restricted to
exactly the matched references named by permission. -/
theorem select_full_reference (R : FloorPlan I) (B : Segment X I V) (permitted : R.Permitted B []) :
    ∃ (a v : ℕ → ℕ) (ha : StrictMono a), StrictMono v ∧ (restrictPlan R a ha).FullReferenceReceipt B v := by
  obtain ⟨U,N,d,c,Z,D,H,g,s,size,prim,nodes,free,rows,a,v,t,ha,hv,ht,_,points,corr,addedRoom⟩ := permitted
  let Q := restrictPlan R a ha
  refine ⟨a,v,ha,hv,?_⟩
  change Q.FullReferenceReceipt B v
  refine ⟨U,N,d,c,Z,D,H,g,s,size,prim,nodes,free,rows,t,ht,?_,corr,?_⟩
  · intro j
    exact points j
  · obtain ⟨pw,c,hp,hc,ev⟩ := addedRoom
    refine ⟨pw,c,hp,hc,?_⟩
    filter_upwards [ev] with q bound
    dsimp only at bound ⊢
    intro x hx fixed
    apply bound x ?_ fixed
    simpa only [Q,restrictPlan_value,restrictPlan_reference,id_eq] using hx

/-- The full-clock receipt is an actual permitted realization. -/
theorem FullReferenceReceipt.permitted {R : FloorPlan I} {B : Segment X I V} {v : ℕ → ℕ}
    (h : R.FullReferenceReceipt B v) (hv : StrictMono v) : R.Permitted B [] := by
  obtain ⟨U,N,d,c,Z,D,H,g,s,size,prim,nodes,free,rows,t,ht,points,corr,room⟩ := h
  exact ⟨U,N,d,c,Z,D,H,g,s,size,prim,nodes,free,rows,id,v,t,strictMono_id,hv,ht,by simp,
    points,corr,room⟩

#print axioms select_full_reference
#print axioms FullReferenceReceipt.permitted

end Hilbert16.CleanRoom.FloorPlan
