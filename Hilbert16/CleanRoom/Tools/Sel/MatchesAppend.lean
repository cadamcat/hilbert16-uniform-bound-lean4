import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MatchesAppend
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.PrefixProfiles
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.MatchedRows
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # Appending the matches of one coordinate replacement, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,310–332,408–435,653–673`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order accuracy pw t offset : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {W : Segment X I Z} {slot τ : ℕ → ℕ}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem matchesThroughSel.append
    (prev : R.matchesThroughSel fr V O slot pw order accuracy offset t)
    {c : Change J.m J.k} (hc : C.changes[t]? = some c)
    (tail : E.Earlier Z)
    (extend : W.changes.take V.changes.length = V.changes)
    (length : W.changes.length = V.changes.length + 1)
    (size : W.shape.length = offset + C.structuralIndex (t + 1))
    (kept : ∀ l ≤ (C.stage t).d, τ l = slot l)
    (added : ∀ {P : Endpoint source} (F : Segment X I P),
      Z.Earlier P → F.changes.take W.changes.length = W.changes →
      (∀ U : Endpoint source, O.Earlier U → U.Earlier Z → R.continuationSel fr F U pw) →
      ∀ σ : ℕ → ℕ, (∀ l ≤ (C.stage (t + 1)).d, σ l = τ l) →
        R.matchedRowsSel fr F σ pw order accuracy (c.extraProfiles R.mode.baseValue)
          ((C.inside t).filter Position.storeOrSolve) (F.inside V.changes.length)) :
    R.matchesThroughSel fr W O τ pw order accuracy offset (t + 1) := by
  refine ⟨size, ?_⟩
  intro P F after initial through σ agree i
  have sub : F.changes.take V.changes.length = V.changes := by
    have eq := congrArg (List.take V.changes.length) initial
    rw [List.take_take, Nat.min_eq_left (by omega), extend] at eq
    exact eq
  have le := (C.stage_mono (Nat.le_succ t)).d_le
  have prior := prev.2 F (tail.trans after) sub
    (fun U start next => through U start (next.trans tail))
    σ (fun l hl => (agree l (hl.trans le)).trans (kept l hl)) i
  have index : F.structuralIndex V.changes.length = offset + C.structuralIndex t :=
    (V.structuralIndex_prefix sub le_rfl).1.trans (V.structuralIndex_last.trans prev.1)
  rw [length, C.prefixInterval_succ, F.prefixInterval_succ, List.filter_append, index]
  by_cases same : C.structuralIndex t = i
  · rw [ite_eq_left same, ite_eq_left (congrArg (offset + ·) same)]
    subst i
    rw [Segment.prefixProfiles_here hc]
    exact prior.append (added F after initial through σ agree)
  · rw [ite_eq_right same, ite_eq_right (by omega : ¬ offset + C.structuralIndex t = offset + i)]
    simpa only [List.filter_nil, List.append_nil, Segment.prefixProfiles_elsewhere hc same] using prior

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.matchesThroughSel.append
