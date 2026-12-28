import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionWindows
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessExtension
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledUniformExtension
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.Calculus.ScheduledUniformTransfers
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
/-! # Appending a scalar on the current scheduled chart

Retain the original context and the common ordinary product. A
calculation on a list of operands adds its own coherence and marks.
All supplies and the new marked readings use the same selected
answers as the joint law.
Source: `03-separation.tex:91–112,142–172,191–205,1211–1255`;
`04-calculus.tex:34–77,191–241,291–313,356–432,505–537,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}

/-- The single new occurrence has the same product and is read on
the chart at its existing coherence order. -/
structure ScheduledAtomOn (V : ServedChart C) (order : ℕ) (Z : FrameAtom C) : Prop where
  domain : Z.core.realDomain = C.realDomain
  marks : TerminalMarksFree Z.core.toPacketAtlas
  reads : ReadsAtMarks V.carrier V.mark Z.core
  coherent : ∀ plan : ∀ R, PlannedPacketRequest Z.core R, PacketCoherence Z.core order plan
  pruned : ZeroPrefixPruned Z.core

set_option maxHeartbeats 5500000 in
theorem ScheduledSourcedChart.appendRule (H : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (geometry : ScheduledAtomOn V order Z)
    (shape : ∀ Q R, Q.SameGrowthShape R → g Q = g R)
    (rule : ListRule V Y H.growth Z g)
    (transfer : rule.TransfersFloors H.answers.toPreparedListAnswerData finSuccEquivLast)
    (preserves : rule.KeepsHeld) :
    Nonempty (ScheduledSourcedChart V near order (Fin.snoc Y Z)) := by
  let place : Fin (v + 1) ≃ Option (Fin v) := finSuccEquivLast
  let L (e) := extendedList Y Z (place e)
  let G (e) := extendedGrowth H.growth g (place e)
  have same : Fin.snoc Y Z = L := by
    funext e
    unfold L place
    induction e using Fin.lastCases with
    | last => rw [Fin.snoc_last, finSuccEquivLast_last]; rfl
    | cast i => rw [Fin.snoc_castSucc, finSuccEquivLast_castSucc]; rfl
  rw [same]
  have shapes (e) (Q R : PacketRequest m n k b) (agrees : Q.SameGrowthShape R) : G e Q = G e R := by
    unfold G
    cases place e with
    | none => exact shape Q R agrees
    | some i => exact H.shape i Q R agrees
  have floors := rule.uniformFloors_extend _ place place.injective transfer preserves H.floors
  let answers := floors.schedule
  have short : answers.toPreparedListAnswerData.ShortWindows := rule.scheduledShortWindows _ place H.short
  have all (e) : ScheduledAtomOn V order (L e) := by
    unfold L
    cases place e with
    | none => exact geometry
    | some i => exact ⟨Subset.antisymm (H.law.inside i) (H.covers i), H.law.marks i,
        H.law.reads.2 i, H.law.coherent i, H.law.zero_pruned i⟩
  have law : ScheduledPreparedFiniteListLaw V near order L :=
    ⟨H.law.service, H.law.windows, H.law.background_marks, fun e => (all e).marks,
      ⟨H.law.reads.1, fun e => (all e).reads⟩, fun e => (all e).coherent,
      ⟨G, shapes, answers, short, floors.announces⟩, fun e => (all e).domain.subset, fun e => (all e).pruned⟩
  obtain ⟨i, head⟩ := H.head
  have first : (L i.castSucc).core = C := by
    unfold L place
    rw [finSuccEquivLast_castSucc]
    exact head
  exact scheduledChart_of_paid close operands law (fun e => (all e).domain.symm.subset)
    ⟨i.castSucc, first⟩ H.carrier H.context_order H.receipts H.retained H.context_rate H.context_classes
    H.context_inputs shapes answers short floors (H.extendedSources rule place law.inside shapes)
    (rule.extendedJoinlessSources _ place H.law.inside law.inside H.shape shapes H.joinless)

#print axioms ScheduledSourcedChart.appendRule

end Hilbert16.CleanRoom.Route
