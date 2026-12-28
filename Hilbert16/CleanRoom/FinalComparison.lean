import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.AnchorToHit
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectSquare
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PowerMovePrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StableComparison
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableSlice
/-! # The final comparison after the selection of corrected points

The continuation uses the same slots and input functions. Read
the comparison of the last independent inputs at their corrected
values and identify that test with the one on the final chart.
Source: `05-elimination.tex:319–332,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ}
  {B' : PacketRegimeWitness E.field.core} {H' : StageHistory source E.slots B'}
  {S : Segment E E H'.endpoint}

theorem Endpoint.StableThrough.lower {l small : ℕ} {free : Fin l → Fin O.k}
    (stable : O.StableThrough E free ρ pw) (le : small ≤ pw)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    O.StableThrough E free ρ small := by
  intro U start last dim
  obtain ⟨move, fixed⟩ := stable start last dim
  exact ⟨PowerMove.lower move le unit, fixed⟩

namespace LiftRequest

theorem inputsAtAnchor.last (estimate : R.inputsAtAnchor V D E ρ pw order accuracy)
    (init : I.Earlier O) (hk : I.k = O.k) (start : O.Earlier E)
    (inp : E.inputAt H'.endpoint S.earlier = id)
    (stable : O.StableThrough H'.endpoint (fun j => Fin.cast hk (V.retention.free j))
      ((V.extend S).hitScale ρ) pw) :
    R.compareAt (V.extend S) D H'.endpoint ρ pw order accuracy := by
  have bound : R.inputsAtAnchor (V.extend S) D E ρ pw order accuracy := estimate
  obtain ⟨old, new, tail, p, proj, retain, low, close⟩ :=
    bound.to_hit init hk stable start S.earlier
  let p' : CommonInputs D H'.endpoint R.mode.fresh := ⟨p.ordinary, p.count, p.base, p.free⟩
  have self : H'.endpoint.Earlier H'.endpoint := Or.inl rfl
  refine ⟨old, new.trans S.earlier, self, p', proj, retain, low, ?_⟩
  have before : (V.extend S).hitAt E tail = H'.endpoint.anchors.point := by
    funext i
    rw [Segment.hitAt, inp]
    rfl
  have after : (V.extend S).hitAt H'.endpoint self = H'.endpoint.anchors.point := by
    funext i
    rw [Segment.hitAt, Endpoint.inputAt_refl self]
    rfl
  rw [before] at close
  rw [after, Endpoint.inputAt_trans new S.earlier, inp]
  exact close

end LiftRequest

#print axioms Endpoint.StableThrough.lower
#print axioms LiftRequest.inputsAtAnchor.last

end Hilbert16.CleanRoom
