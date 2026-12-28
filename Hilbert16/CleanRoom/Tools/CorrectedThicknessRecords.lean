import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.ApproximateAnchor
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectionTransfer
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AlignedSectionReferences
import Hilbert16.CleanRoom.Tools.CorrectedThicknessExogenous
/-! # Record accuracy at the prescribed ambient references

For thickness the retained record positions are in bijection with
those of the lower member. The corrected ambient records differ
from its lifted lower hit by the prescribed power, and the lower
records already have that accuracy at their original references.
Source: `05-elimination.tex:943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {M : Layout V e' r'}
  {old new : Powers} {precision : ℕ}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The measured lower records and the actual inverse correction
pay the record error on the ambient reference clock. -/
theorem Corrected.record_error_of_lower (h : R.Corrected M R.ambientReferenceWidth old new precision)
    (count : r' = r)
    (lower : L.RecordError R.referenceWidth
      (fun a j => J.anchors.point (J.indexAt D C.earlier a) (L.records j)) precision) :
    M.RecordError (R.ambientReferenceWidth ∘ I.indexAt E V.earlier)
      (fun a j => I.anchors.point (I.indexAt E V.earlier a) (M.records j)) precision := by
  obtain ⟨valid,time,p,K,kept,retain,hK,accurate⟩ := h
  obtain ⟨_,_,keep,remaining,ht,placed,records,extra,all,used,indices⟩ := kept
  have bij := (Fintype.bijective_iff_injective_and_card (⇑keep)).mpr
    ⟨keep.injective,by simp [count]⟩
  obtain ⟨C₀,hC₀,lower⟩ := lower
  refine ⟨K+C₀,add_pos hK hC₀,?_⟩
  filter_upwards [accurate 1 one_pos,ht.tendsto_atTop.eventually lower] with a acc lower
  have exactOutput : M.output a (M.anchor a) = M.record (E.anchors.point a) := by
    rw [Layout.output,M.assemble_anchor valid.1]
  let w := R.ambientReferenceWidth (I.indexAt E V.earlier a)
  have tick : w = R.ambientReferenceWidth (R.referenceIndex (time a)) := congrArg R.ambientReferenceWidth (indices a)
  have width : w = R.referenceWidth (time a) := tick.trans (R.ambientReferenceWidth_at _)
  have pos : 0 < w := tick.symm ▸ acc.1
  let ref : Space r' := fun j => I.anchors.point (I.indexAt E V.earlier a) (M.records j)
  let hit : Space r' := fun j => R.ambientHit (time a) (M.records j)
  have near : ‖hit-ref‖ ≤ C₀ * w^precision := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC₀.le (pow_nonneg pos.le precision))).mpr
    intro j
    obtain ⟨l,rfl⟩ := bij.2 j
    have read : I.anchors.point (R.referenceIndex (time a)) (R.ambientSlot (L.records l)) =
        J.anchors.point (J.indexAt D C.earlier (time a)) (L.records l) := R.augmented.anchor_inclusion _ _
    simp only [hit,ref,Pi.sub_apply,records,ambientHit_slot,indices,read]
    rw [width]
    exact (norm_le_pi_norm (L.record (D.anchors.point (time a)) -
      (fun j => J.anchors.point (J.indexAt D C.earlier (time a)) (L.records j))) l).trans lower
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,last⟩ := acc
  rw [exactOutput,← tick] at last
  change ‖M.record (E.anchors.point a) - ref‖ ≤ (K+C₀)*w^precision
  calc _ = ‖(M.record (E.anchors.point a)-hit)+(hit-ref)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖M.record (E.anchors.point a)-hit‖ + ‖hit-ref‖ := norm_add_le _ _
    _ ≤ K*w^precision + C₀*w^precision := add_le_add last near
    _ = _ := by ring

#print axioms Corrected.record_error_of_lower

end Hilbert16.CleanRoom.LiftRequest
