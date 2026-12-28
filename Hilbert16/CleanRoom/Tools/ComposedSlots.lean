import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.BoundedPlainVisibleComposition
import Hilbert16.CleanRoom.Tools.CalibrationReplayTrace
import Hilbert16.CleanRoom.Tools.ComposedRecords
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.RecipeStartCompose
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # Names and restrictions of the composed calculation

A start which repeats the operations of a chart stores no further name, so the
names of the composed calculation are those of the prefix read through the
response. The replay restricts no independent ordinary input, so neither does
the composed calculation.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–118,627–635`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A visible start stores no further name. -/
theorem Retention.RepeatedStart.count {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.RepeatedStart s) : X.d = D.d := by
  rcases h with ⟨rfl,_,_⟩ | ⟨_,_,steps,_,_,_⟩
  · rfl
  · exact steps.count

/-- The distinguished name of the composed calculation is the name which the
response reads at the distinguished name of the prefix. -/
theorem composed_outputSlot_val {X I E J I' E' : Endpoint source}
    (C : Segment X I E) (V : Segment X J I') (S : Segment E I' E') (q : Retention I J)
    (ret : V.retention = C.retention.compose q) (countQ : I.d = J.d) (countP : E.d = I'.d)
    (i : Fin (X.d+1)) (h₁ : X.d ≤ E'.d) (h₂ : X.d ≤ E.d) (h₃ : E.d ≤ E'.d) :
    ((V.extend S.suffix).outputSlot i h₁).val = (S.outputSlot (C.outputSlot i h₂) h₃).val := by
  unfold Segment.outputSlot
  simp only [Fin.coe_castLE]
  have read : (V.extend S.suffix).retention = C.retention.compose q := ret
  rw [read]
  show (q.slot (C.retention.slot i)).val =
    (S.retention.slot (Fin.castLE (Nat.succ_le_succ C.earlier.d_le) (C.retention.slot i))).val
  rw [q.slot_eq_cast countQ,S.retention.slot_eq_cast countP]
  simp

/-- The replayed prefix followed by the response restricts no independent
ordinary input. -/
theorem composed_noRestriction {X I E J I' E' : Endpoint source}
    (C : Segment X I E) (V : Segment X J I') (S : Segment E I' E') (q : Retention I J)
    (pairs : List.Forall₂ (LiftedReplay source (I'.n-E.n) q.free) C.changes V.changes)
    (old : C.noRestriction) (new : S.noRestriction) : (V.extend S.suffix).noRestriction := by
  apply Segment.extend_no_restriction
  · exact Change.noRestriction_of_matched_instructions pairs (fun h => h.1.1) old
  · exact new

#print axioms Retention.RepeatedStart.count
#print axioms composed_outputSlot_val
#print axioms composed_noRestriction

end Hilbert16.CleanRoom
