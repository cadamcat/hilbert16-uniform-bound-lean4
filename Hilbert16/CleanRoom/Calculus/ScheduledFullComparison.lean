import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.PositiveBoundedCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledEquationReads
import Hilbert16.CleanRoom.Calculus.ScheduledDelayedInside
/-! # The common comparison graph for a regular square

The negative terms are estimated first, with their full marked
reading. The interior estimates start later by the uniform distance
needed for the safe column. This yields the original angular reply
on the selected determinations and one graph for all later words.
Source: `04-calculus.tex:197–241,494–605,663–694,795–939`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k v q d : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {members : Fin v → FrameAtom K}

theorem ScheduledSourcedChart.angularReplies (H : ScheduledSourcedChart V near order members)
    (close : UsesPaidContinuations K) (operands : DerivativeRule.PreparedOperands K)
    (e : Fin v) (positive : (members e).core.tree.array.IsPositive) :
    PositiveAngularRepliesBounded (H.datum e) (H.paths e) V.mark := by
  have delay : 0 ≤ bandDelay := by unfold bandDelay; linarith [bandSpan_pos]
  exact positiveAngularReplies_of_coreMarkWithStart (mode := .bounded) (fromLead := true)
    (earlier := fun t => t - bandDelay) (fun _ => sub_le_self _ delay) (H.forward e) (fun _ => rfl)
    (positiveAnalyticCoreMark_of_partsFrom (later := fun t => t + bandDelay)
      (fun _ _ h => le_sub_iff_add_le.mpr h)
      (negativeCoreAskedAfter_of_rate ((H.cleanup e positive).comparisonRate))
      (H.delayedMember close operands e))

theorem ScheduledSourcedChart.equationReplies (H : ScheduledSourcedChart V near order members)
    (close : UsesPaidContinuations K) (operands : DerivativeRule.PreparedOperands K)
    (e : Fin v) (positive : (members e).core.tree.array.IsPositive) :
    SelectedBoundedPreparedRepliesInReservedClasses (H.datum e) (H.paths e) V.mark :=
  selectedBoundedPreparedRepliesInReservedClasses_of_replies (H.angularReplies close operands e positive)
    (H.forward e) (H.calibrated e) (rebaseRooms_of_receipts (H.data e)) positive (H.law.zero_pruned e)
    (H.prepared e positive)

variable {u : Space q} {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {service : ScheduledPreparedEvaluationService Y B}

end Hilbert16.CleanRoom.Route
