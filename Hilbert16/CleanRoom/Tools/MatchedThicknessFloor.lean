import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.MatchedThicknessFloorCore
import Hilbert16.CleanRoom.Tools.MatchedThicknessFloorValue
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.SingleThicknessAssembly
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The matched floor of a completed ordinary coordinate

Choose the extension on the exact completed clock. A suffix consisting
of ordinary changes without corrections introduces no new corrected
primitive inputs. The chosen extension therefore uses the same fixed
references as the completed block.
Source: `05-elimination.tex:636–649,710–729,1009–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace FloorPlan

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A permitted realization on the selected sequence of a plain
completed suffix is permitted on that suffix itself, if the suffix
has no point corrections. The original primitive comparison and
added free room serve the same clock. -/
theorem overSelection_permitted {X W : Endpoint source}
    (B : Segment X X W) (plain : B.Plain)
    (noAdjust : Instruction.adjust ∉ B.changes.flatMap Change.instructions)
    (Q : FloorPlan (X.select (X.indexAt W B.earlier) (Endpoint.indexAt_strictMono B.earlier)))
    (allowed : Q.Permitted (Segment.identity _) []) :
    (overSelection X (X.indexAt W B.earlier) (Endpoint.indexAt_strictMono B.earlier) Q).Permitted B [] := by
  let u := X.indexAt W B.earlier
  have hu : StrictMono u := Endpoint.indexAt_strictMono B.earlier
  let E := X.select u hu
  let R := overSelection X u hu Q
  have before : X.Earlier E := X.history.subsequence_earlier u hu
  have clockE : X.indexAt E before = u := X.history.subsequence_indexAt u hu before
  have first : E.first = W.first := before.same_first.trans B.earlier.same_first.symm
  have indices : E.index = W.index := by
    change (X.select u hu).index = W.index
    rw [Endpoint.select_index, B.earlier.index_eq]
  have after : Instruction.adjust ∉ W.instructions.drop X.instructions.length := by
    rw [← B.expands,List.drop_left]
    exact noAdjust
  have oldAncestor (C : Endpoint source) (h : C.Earlier W)
      (last : C.path.getLast?.map Position.instruction = some .adjust) : C.Earlier E :=
    (B.earlier.adjust_before h after last).trans before
  have adjustedClock (v : ℕ → ℕ) (C : Endpoint source) (hW : C.Earlier W)
      (hX : C.Earlier X) (hE : C.Earlier E) : C.indexAt W hW ∘ v = C.indexAt E hE ∘ v := by
    rw [show C.indexAt W hW = C.indexAt X hX ∘ u from Endpoint.indexAt_trans hX B.earlier,
      show C.indexAt E hE = C.indexAt X hX ∘ u from by rw [Endpoint.indexAt_trans hX before,clockE]]
  obtain ⟨U,N,d,c,Z,D,H,g,s,size,prim,nodes,free,rows,a,v,t,ha,hv,ht,_,points,corr,room⟩ := allowed
  let Y := H.endpoint
  have transferred (K : Endpoint source) (same : E.first = K) :
      ∃ (g' : Retention K Y) (size' : N - K.n = R.extension.ordinaryCount - X.n),
        g'.Primitive s ∧ HEq g'.node R.extension.oldNode ∧ HEq g'.free R.free ∧
        R.primitiveRows (Z 0).core (size' ▸ Nat.sub_le N K.n) ∧
        (∀ a₀ (j : Fin Y.n), j ∉ range g'.ordinary →
          ∀ l : Fin R.extension.ordinaryCount, j.val = l.val →
            Y.field.ordinaryInput (Y.anchors.point (t a₀)) j = R.extension.flag.ordinary (a a₀) l) ∧
        (∀ a₀ (j : Fin R.extension.freeCount), j ∉ range g'.free →
          Y.field.freeInput (Y.anchors.point (t a₀)) j =
            R.extension.flag.sequence.scale (a a₀) (R.extension.signature.freeNode j)) ∧
        correctedFrom K E Y g' v t := by
    subst K
    exact ⟨g,size,prim,nodes,free,rows,fun a₀ => (points a₀).2.2.2.1,
      fun a₀ => (points a₀).2.2.2.2,corr⟩
  obtain ⟨g',size',prim',node',free',rows',ord',large',corr'⟩ := transferred W.first first
  refine ⟨U,N,d,c,Z,D,H,g',s,size',prim',node',free',rows',a,v,t,ha,hv,ht,by simp,?_,?_,?_⟩
  · intro j
    have p := points j
    have sub : Q.extension.subsequence (a j) = v j := by
      simpa only [Endpoint.indexAt_self, id_eq] using p.2.1
    refine ⟨?_,?_,?_,ord' j,large' j⟩
    · change X.index (u (Q.extension.subsequence (a j))) = W.index (v j)
      rw [sub,← indices,Endpoint.select_index]
      rfl
    · change u (Q.extension.subsequence (a j)) = u (v j)
      rw [sub]
    · exact p.2.2.1.trans (congrFun indices (v j))
  · intro C start later last
    have hX := B.earlier.adjust_before later after last
    have hE := hX.trans before
    obtain ⟨y,proj,add,reg,r,pos,near⟩ := corr' C start hE last
    refine ⟨y,fun j => ?_,add,reg,r,pos,near⟩
    exact (proj j).trans (congrArg (fun q => W.first.inputAt C start (C.anchors.point q))
      (congrFun (adjustedClock v C later hX hE) j).symm)
  · exact (overSelection_addedRoom X u hu Q _ a).mpr room

/-- No modification of the chosen unit or strict exponent is needed
when the same floor is read on the original sequence. -/
theorem overSelection_realizes {X W : Endpoint source} (B : Segment X X W) (plain : B.Plain)
    (δ : NumericalWidth)
    (Q : FloorPlan (X.select (X.indexAt W B.earlier) (Endpoint.indexAt_strictMono B.earlier)))
    (realized : Q.Realizes (Segment.identity _) (alongFloor δ (X.indexAt W B.earlier) (Endpoint.indexAt_strictMono B.earlier))) :
    (overSelection X (X.indexAt W B.earlier) (Endpoint.indexAt_strictMono B.earlier) Q).Realizes B δ := by
  obtain ⟨lim,c,K,hc,hK,cmp⟩ := realized
  refine ⟨?_,c,K,hc,hK,?_⟩
  · have eq : (overSelection X (X.indexAt W B.earlier) (Endpoint.indexAt_strictMono B.earlier) Q).value = Q.value :=
      funext (overSelection_value X _ _ Q)
    rw [eq]
    exact lim
  · rw [plain.2, overSelection_subsequence]
    simpa only [overSelection_value,alongFloor,Function.comp_apply,Segment.identity,id_eq] using cmp

end FloorPlan

namespace InductionCases

/-- Insert the floor on the selected clock of the actual completed
ordinary block, and transfer its primitive receipt to that block. -/
theorem match_single_thickness (origin : RootCertificate P A) : MatchSingleThickness origin := by
  intro retest insert X W i δ B L block
  let u := X.indexAt W B.earlier
  have hu : StrictMono u := Endpoint.indexAt_strictMono B.earlier
  obtain ⟨Q,realized,allowed⟩ := insert retest (X.select u hu) (alongFloor δ u hu)
  exact ⟨FloorPlan.overSelection X u hu Q,
    FloorPlan.overSelection_realizes B block.1 δ Q realized,
    FloorPlan.overSelection_permitted B block.1 block.2.1 Q allowed⟩

#print axioms match_single_thickness

end InductionCases
end Hilbert16.CleanRoom
