import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ApproximateAnchor
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ConditionedSelection
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
/-! # The common positions after correction

Selection and adjustment do not add a variable or change the order
of any recorded input. The identical permutation therefore gives
the same physical and exogenous positions at the selected times.
Source: `05-elimination.tex:233–245,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {time s : ℕ → ℕ}
  {B' : PacketRegimeWitness E.field.core} {H' : StageHistory source E.slots B'}
  {S : Segment E E H'.endpoint} {M' : Layout (V.extend S) e' r'}

theorem keepsAt.select (layout : R.keepsAt M time)
    (strict : StrictMono s) (idx : E.indexAt H'.endpoint S.earlier = s)
    (perm : M'.perm = M.perm) (records : M'.records = M.records)
    (extra : M'.exogenous = M.exogenous) : R.keepsAt M' (time ∘ s) := by
  obtain ⟨de, dr, keep, remaining, ht, place, read, remain, unused, used, clock⟩ := layout
  refine ⟨de, dr, keep, remaining, ht.comp strict, ?_, ?_, ?_, unused, ?_, ?_⟩
  · obtain ⟨p, hp, low, old, upper, fresh, consumed⟩ := place
    let p' : CommonInputs D H'.endpoint R.mode.fresh := ⟨p.ordinary, p.count, p.base, p.free⟩
    refine ⟨p', hp, ?_⟩
    rw [perm]
    exact ⟨low, old, upper, fresh, consumed⟩
  · rw [records]
    exact read
  · rw [extra]
    exact remain
  · rw [records]
    exact used
  · intro a
    rw [Endpoint.indexAt_trans V.earlier S.earlier, idx, Function.comp_apply, clock]
    rfl

theorem approximate_select (R : LiftRequest X I L) (extra : M'.exogenous = M.exogenous)
    (i : ℕ) :
    R.approximate M' (time ∘ s) i = R.approximate M time (s i) := by
  unfold approximate
  rw [extra]
  rfl

#print axioms keepsAt.select
#print axioms approximate_select

end Hilbert16.CleanRoom.LiftRequest
