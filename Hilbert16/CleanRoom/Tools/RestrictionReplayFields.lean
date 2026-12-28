import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # Flags and clocks under the same retained insertion -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y I J E : Endpoint source}

private theorem index_of_heq {a a' c c' : ℕ} (ha : a = a') (hc : c = c')
    {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'} (same : HEq f g) (i : Fin a) :
    Fin.cast hc (f i) = g (Fin.cast ha i) := by
  subst a'
  subst c'
  rw [eq_of_heq same]
  rfl

/-- The suffix after replay retains the same flag nodes and free
positions as the two original segments. -/
theorem replay_positions (B : Segment X X Y) (V : Segment X I J) (S : Segment Y J E)
    (plain : B.Plain) (ins : S.retention.sameInsertion V.retention) :
    (∀ i, (V.extend S.suffix).oldNode i = S.oldNode (B.oldNode i)) ∧
    ∀ i, (V.extend S.suffix).oldFree i = S.oldFree (B.oldFree i) := by
  constructor
  · intro i
    rw [plain.oldNode]
    apply Fin.ext
    change (V.retention.node i).val = (S.retention.node (Fin.cast B.sameFlag i)).val
    exact congrArg (fun j : Fin J.m => j.val) (index_of_heq B.sameFlag V.sameFlag ins.1 i)
  · intro i
    rw [plain.oldFree]
    apply Fin.ext
    change (V.retention.free i).val = (S.retention.free (Fin.cast B.sameFree i)).val
    exact congrArg (fun j : Fin J.k => j.val) (index_of_heq B.sameFree V.sameFree ins.2.1 i)

/-- The clock of the replay agrees eventually with the composed clock;
the lower suffix takes a strictly increasing sequence of indices. -/
theorem replay_clock_eventually (B : Segment X X Y) (V : Segment X I J) (S : Segment Y J E)
    (plain : B.Plain) (before : V.retention.SameStage V.clock)
    (after : S.retention.SameStage S.clock) :
    ∀ᶠ a in atTop, (V.extend S.suffix).index a = (B.index ∘ S.index) a := by
  rw [extend_index, plain.index]
  have clock := Retention.SameStage.ancestor_clock before after B.earlier V.earlier
  exact (Endpoint.indexAt_strictMono S.earlier).tendsto_atTop.eventually clock

#print axioms replay_positions
#print axioms replay_clock_eventually

end Hilbert16.CleanRoom.Segment
