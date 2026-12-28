import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticAnswer
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticClosure
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledGatherEntries
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.Calculus.ScheduledInternalItems
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # The finite union of the demands of the analytic operands

The old answer already includes the source plan for the output and
the Taylor terms used at each operand. At a later request, first
pass to the closed output and then to the operand terms. Repeated
occurrences of one operand can use the union of their demands.
Source: `03-separation.tex:91–112,132–147,191–205`,
`04-calculus.tex:141–158,245–306,417–429,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Series
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)
open Hilbert16.AnalyticOperations.OrdinaryData (completedAnalyticPacketTree)
open private preparedAppendReaders mem_preparedAppendReaders from Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend

variable {Tag : Type} {m n k v s w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
  (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v))

local notation "tree" => completedAnalyticPacketTree H

def SourcePlanPreserves (K : PacketCore Tag F n b) : Prop :=
  ∀ R Q : PacketRequest m n k b, HeldItemsCovered R Q → HeldEntryPrefixes R Q →
    HeldItemsCovered (sourceNext K R) (sourceNext K Q) ∧ HeldEntryPrefixes (sourceNext K R) (sourceNext K Q)

theorem memberRequest_earlier (preserves : SourcePlanPreserves (core H rm))
    {O R Q : PacketRequest m n k b} (closed : ClosedDemands (core H rm) R)
    (held : HeldItemsCovered (O.withItems R) Q) (entries : HeldEntryPrefixes (O.withItems R) Q) :
    HeldItemsCovered (O.withItems (memberRequest T tree R)) (memberRequest T tree ((analyticClosure H rm).next Q)) ∧
    HeldEntryPrefixes (O.withItems (memberRequest T tree R)) (memberRequest T tree ((analyticClosure H rm).next Q)) := by
  obtain ⟨kept, prefixKept⟩ := preserves _ _ held entries
  have earlier : (sourceNext (core H rm) (O.withItems R)).Refines (O.withItems R) :=
    ⟨closed.labels, subset_rfl, subset_rfl, closed.uses, le_rfl, fun _ => le_rfl, fun _ h => h,
      subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩
  have current : ClosedDemands (core H rm) ((analyticClosure H rm).next Q) :=
    (analyticClosure H rm).next_closed Q Q.ordinary
  obtain ⟨items, entry⟩ := memberRequest_items_held H rm current
    (kept.ofEarlier earlier rfl) (prefixKept.ofEarlier earlier rfl)
  exact ⟨⟨items.labels, items.uses, items.normalizations, items.transitions, items.earlierTransitions⟩, entry⟩

set_option maxHeartbeats 1800000 in
theorem scheduledAnalyticGather_held (preserves : SourcePlanPreserves (core H rm))
    (A : ScheduledAnalyticAnswer S w) (P : Set (Fin w)) (R : ListRequest m n k w b)
    (on : ScheduledAnalyticAnswer.On c₀ input H rm S place A P)
    (held : ∀ e ∈ P, HeldItemsCovered ((A.working S).member e) (R.member e))
    (entries : ∀ e ∈ P, HeldEntryPrefixes ((A.working S).member e) (R.member e))
    (controls : PacketRequest m n k b) (x : Fin v) :
    let O := (S.working A.inner).member x
    let ask := (preparedAppendGather c₀ input H rm S place A.inner P R controls).member x
    HeldItemsCovered O ask ∧ HeldEntryPrefixes O ask := by
  let W := S.working A.inner
  let readers := preparedAppendReaders c₀ input place P x
  let need := fun e => preparedAppendAsked H rm (R.member e) (place e)
  have each (e) (mem : e ∈ readers) :
      HeldItemsCovered (W.member x) (need e) ∧ HeldEntryPrefixes (W.member x) (need e) := by
    obtain ⟨present, o, rfl⟩ := (mem_preparedAppendReaders c₀ input place).mp mem
    have paid := (on.2.2 e present).1
    have fitted := (on.2.2 e present).2.1
    unfold need
    cases h : place e with
    | none =>
      rw [h] at paid fitted
      have old := paid o
      have read := (refines_iff.mp old).2
      have lowered : (W.controls.withItems (memberRequest T tree (A.items e))).Refines
          (W.member (appendOperand c₀ input none o)) :=
        ⟨read.labels, subset_rfl, read.words, read.uses, le_rfl, fun _ => le_rfl, read.transitions,
          read.normalizations, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, read.named⟩
      obtain ⟨items, prefixes⟩ := memberRequest_earlier H rm preserves fitted.1 (held e present) (entries e present)
      exact ⟨items.ofEarlier lowered rfl, prefixes.ofEarlier lowered rfl⟩
    | some y =>
      rw [h] at paid
      exact ⟨(held e present).ofEarlier paid rfl, (entries e present).ofEarlier paid rfl⟩
  have keep := HeldItemsCovered.gatherInputs W.controls (W.items x) need readers (fun e mem => (each e mem).1)
  have prefixKept := HeldEntryPrefixes.gatherInputs W.controls (W.items x) need readers (fun e mem => (each e mem).2)
  exact ⟨keep.reitem controls, prefixKept⟩

#print axioms memberRequest_earlier
#print axioms scheduledAnalyticGather_held

end Hilbert16.CleanRoom.PositiveAnalytic
