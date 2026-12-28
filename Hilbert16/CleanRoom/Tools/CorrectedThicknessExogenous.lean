import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.ApproximateAnchor
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AlignedSectionReferences
import Hilbert16.CleanRoom.Tools.ExogenousReferenceAlignment
/-! # Exact exogenous references in the corrected thickness lift

The inverse correction holds the exogenous block of the approximate
layout point fixed. That block is read from the lower corrected hit,
whose exogenous inputs are its prescribed reference values. The actual
section identifies those values with the ambient reference values.
Source: `05-elimination.tex:84–98,383–401,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {M : Layout V e' r'}
  {ρ : ℕ → ℝ} {old new : Powers} {precision : ℕ}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual correction keeps the exact prescribed exogenous
references whenever the lower member has kept its own. -/
theorem Corrected.exogenous_anchors_kept (h : R.Corrected M ρ old new precision)
    (lower : L.ExogenousAnchorsKept) : M.ExogenousAnchorsKept := by
  obtain ⟨_,time,p,K,kept,retain,hK,accurate⟩ := h
  obtain ⟨_,_,keep,remaining,ht,placed,records,extra,all,used,indices⟩ := kept
  filter_upwards [accurate 1 one_pos,ht.tendsto_atTop.eventually lower] with a ha hb j
  have exo : V.atStart (E.anchors.point a) (M.exogenous j) = R.ambientHit (time a) (M.exogenous j) := by
    rw [M.unchanged _ (E.anchors.admissible a)]
    have value := congrFun ha.2.2.2.2.1 j
    simpa only [unknownBlock,Layout.anchor,LiftRequest.approximate,LiftRequest.withParameter,Fin.append_right] using value
  have read : I.anchors.point (R.referenceIndex (time a)) (R.ambientSlot (L.exogenous (remaining j))) =
      J.anchors.point (J.indexAt D C.earlier (time a)) (L.exogenous (remaining j)) :=
    R.augmented.anchor_inclusion _ _
  rw [exo,extra,ambientHit_slot,indices]
  change C.atStart (D.anchors.point (time a)) (L.exogenous (remaining j)) = _
  exact (hb (remaining j)).trans read.symm

#print axioms Corrected.exogenous_anchors_kept

end Hilbert16.CleanRoom.LiftRequest
