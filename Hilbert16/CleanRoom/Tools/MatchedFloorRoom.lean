import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CoarseIdentity
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.MatchedFloorRestriction
import Hilbert16.CleanRoom.Tools.MatchedThicknessInitialRoom
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The initial room on the matched reference sequence

A permitted realization includes a common subsequence of the chosen
active hits. Restrict its flag to that subsequence before applying the
initial-room theorem. Reading the resulting chart on the unselected
extension preserves all added background functions and widths.
Source: `05-elimination.tex:636–673,710–729,1009–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X W : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A common clock can be enforced in every initial-room witness.
The room is supplied before any accuracy, with the old free coordinates
kept fixed. -/
theorem matched_initial_room (R : FloorPlan X) (B : Segment X X W) (plain : B.Plain)
    (δ : NumericalWidth) (ok : R.Realizes B δ) (permitted : R.Permitted B [])
    (retest : InductionCases.Retests source) (room : InductionCases.InitialRoom source) :
    R.OnChart fun J p s w =>
      (∃ (v : ℕ → ℕ), StrictMono v ∧ s = X.indexAt W B.earlier ∘ v) ∧
      ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn J.anchors.point (w.current J ∘ J.anchors.point)
        pw (frozenSlice p.free J.anchors.point) J.field.core.realDomain := by
  obtain ⟨U,N,d,c,Z,D,H,g,s,size,prim,nodes,free,rows,a,v,t,ha,hv,ht,_,points,corr,addedRoom⟩ := permitted
  let Q := restrictPlan R a ha
  have allowed : Q.Permitted B [] := by
    refine ⟨U,N,d,c,Z,D,H,g,s,size,prim,nodes,free,rows,id,v,t,strictMono_id,hv,ht,by simp,?_,corr,?_⟩
    · intro q
      exact points q
    · obtain ⟨pw,c,hp,hc,ev⟩ := addedRoom
      refine ⟨pw,c,hp,hc,?_⟩
      filter_upwards [ev] with q bound
      dsimp only at bound ⊢
      intro x hx fixed
      apply bound x ?_ fixed
      simpa only [Q,restrictPlan_value,restrictPlan_reference,id_eq] using hx
  -- Apply the initial-room assertion to exactly this restricted plan.
  have qok' : Q.Realizes B δ := R.restrictPlan_realizes B δ a ha ok
  obtain ⟨Tag,d',Y,A,H',p,t',ht',node,free',ordinary,pts,scales,added,initial,reg,width,family⟩ :=
    room retest X δ Q (Q.realizes_identity B plain δ qok') (Q.permitted_identity B allowed)
  have reg' : (R.widthAt d').Regular H'.endpoint := by
    simpa only [Q,restrictPlan_widthAt] using reg
  refine ⟨Tag,d',Y,A,H',p,a ∘ t',ha.comp ht',node,free',ordinary,pts,scales,added,initial,reg',?_,?_⟩
  · filter_upwards [width] with q hq
    simpa only [Q,restrictPlan_widthAt,Function.comp_apply] using
      hq.trans (restrictPlan_value R a ha (t' q))
  · intro w same new moderate
    refine ⟨⟨v ∘ t',hv.comp ht',?_⟩,family w same new moderate⟩
    funext q
    exact (points (t' q)).2.1

#print axioms matched_initial_room

end Hilbert16.CleanRoom.FloorPlan
