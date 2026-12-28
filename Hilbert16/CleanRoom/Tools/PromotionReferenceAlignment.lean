import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.ApproximateAnchor
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.EmptyRecords
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedCoarseOutput
import Hilbert16.CleanRoom.Tools.ExogenousReferenceAlignment
import Hilbert16.CleanRoom.Tools.PromotionReferencePoint
/-! # The common calibrated reference of a measured center member

The active reference is taken at its completed hit. The actual
selected member reads those same record values at its retested
starting anchors. With the prescribed exogenous inputs fixed,
the desired ambient point at those records is exactly the
selected physical reference anchor. Source:
`05-elimination.tex:383–401,636–673,836–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace LiftRequest

variable {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

/-- The selected lower anchor is the corresponding independent
part of the actual ambient physical reference. -/
theorem augmented_anchor_slot (a : ℕ) (j : Fin (J.n+J.k)) :
    I.anchors.point (R.centerIndex a) (R.ambientSlot j) = J.anchors.point a j := by
  apply Endpoint.restrict_anchors R.augmented.2.2.2.1 R.augmented.2.2.2.2 a
  change ((R.augmented.inclusion j).val < J.n ∧ j.val = (R.augmented.inclusion j).val) ∨
    (J.n < (R.augmented.inclusion j).val ∧ j.val+1 = (R.augmented.inclusion j).val)
  rw [R.augmented.inclusion_val]
  split <;> omega

/-- With the exogenous reference unchanged, filling the exact
reference record slots gives the literal physical anchor. -/
theorem referenceRecordPoint_eq_anchor (hits : C.Hits) (kept : L.ExogenousAnchorsKept) :
    ∀ᶠ a in atTop,
      R.referenceRecordPoint (fun a j => J.anchors.point (J.indexAt D C.earlier a) (L.records j)) a =
        I.anchors.point (R.referenceIndex a) := by
  filter_upwards [(Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually C.initial.project_anchors,kept] with a start exo
  let records := fun a j => J.anchors.point (J.indexAt D C.earlier a) (L.records j)
  funext i
  change R.referenceRecordPoint records a i = I.anchors.point (R.referenceIndex a) i
  rcases R.augmented.cases_index i with rfl | ⟨j,rfl⟩
  · exact R.referenceRecordPoint_transverse records a
  change R.referenceRecordPoint records a (R.ambientSlot j) = I.anchors.point (R.referenceIndex a) (R.ambientSlot j)
  have sectRead := R.augmented_anchor_slot (J.indexAt D C.earlier a) j
  change I.anchors.point (R.referenceIndex a) (R.ambientSlot j) = _ at sectRead
  rw [sectRead]
  by_cases old : j ∈ range C.retention.position
  · obtain ⟨q,rfl⟩ := old
    rw [← R.position_section,R.referenceRecordPoint_old,R.position_section,R.ambientHit_slot]
    have read := congrFun ((hits.exact_hit a).trans start.symm) q
    change C.retention.project (C.atStart (D.anchors.point a)) q = C.retention.project (J.anchors.point (J.indexAt D C.earlier a)) q at read
    rw [C.retention.project_eq] at read
    change C.atStart (D.anchors.point a) (C.retention.position q) = _
    simpa only [coordinateSelector_apply] using read
  · rcases (L.added j).mpr old with ⟨q,rfl⟩ | ⟨q,rfl⟩
    · exact R.referenceRecordPoint_records records a q
    · rw [R.referenceRecordPoint_exogenous,R.ambientHit_slot]
      exact exo q

/-- The measured record error therefore controls the full independent
ambient displacement at its original physical reference. -/
theorem ambientHit_error_of_exogenous_kept (hits : C.Hits) (kept : L.ExogenousAnchorsKept)
    {ρ : ℕ → ℝ} {accuracy : ℕ}
    (records : L.RecordError ρ (fun a j => J.anchors.point (J.indexAt D C.earlier a) (L.records j)) accuracy) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
      dist (R.ambientHit a) (I.anchors.point (R.referenceIndex a)) ≤ K * ρ a^accuracy := by
  obtain ⟨K,hK,bound⟩ := R.referenceRecordPoint_error records
  refine ⟨K,hK,?_⟩
  filter_upwards [bound,R.referenceRecordPoint_eq_anchor hits kept] with a ha eq
  rwa [← eq]

end LiftRequest

variable {X I V J E : Endpoint source} {B : Segment X I V} {C : Segment X J E} {L : Layout C e r}
  {p : Retention I J} {s : ℕ → ℕ} {w : StageWidth J} {i : Fin (X.d+1)}
  {plan : List (PendingStep I.m I.k)} {refs : Fin r ↪ Fin (I.n+I.k)}
  {M order accuracy : ℕ} {D : PrefixData J}

/-- Alignment of a completed active block makes the measured member's
record accuracy an accuracy at its very own retested start anchors.
The two original clocks agree at the measured exact hit. -/
theorem MeasuredMember.record_error_at_aligned_reference
    (h : MeasuredMember i B plan refs p s w M order accuracy D C L)
    (start : p.Starts s) (aligned : B.ReferenceAligned) :
    L.RecordError (C.hitScale (w.current J ∘ J.anchors.point))
      (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy := by
  obtain ⟨ok,keeps,_,records,_,_,_,_,v,clock,error⟩ := h
  have hv : Tendsto v atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro j
    filter_upwards [clock,E.history.strict.tendsto_atTop.eventually (eventually_ge_atTop (V.index j))] with a ha hg
    apply V.history.strict.le_iff_le.mp
    change V.index j ≤ V.index (v a)
    change V.index j ≤ E.index a at hg
    rwa [ha]
  have exactIndex : ∀ᶠ a in atTop, I.indexAt V B.earlier (v a) = s (J.indexAt E C.earlier a) := by
    filter_upwards [clock,hv.eventually B.reference_clock,C.reference_clock] with a ht hb hc
    have read := X.history.strict.injective (hb.trans (ht.trans hc.symm))
    apply B.clock_strict.injective
    change B.index (v a) = B.clock (s (J.indexAt E C.earlier a))
    change B.index (v a) = C.clock (J.indexAt E C.earlier a) at read
    rw [keeps.1] at read
    exact read
  obtain ⟨K,hK,err⟩ := error
  refine ⟨K,hK,?_⟩
  filter_upwards [err,hv.eventually aligned,exactIndex,
    (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually start.project_anchors] with a ha hb hi hp
  have eq : (fun j => I.inputAt V B.earlier (V.anchors.point (v a)) (refs j)) =
      fun j => J.anchors.point (J.indexAt E C.earlier a) (L.records j) := by
    funext j
    rw [hb,hi,records]
    have read := congrFun hp (refs j)
    rw [p.project_eq] at read
    simpa only [coordinateSelector_apply] using read.symm
  rwa [eq] at ha

#print axioms LiftRequest.augmented_anchor_slot
#print axioms LiftRequest.referenceRecordPoint_eq_anchor
#print axioms LiftRequest.ambientHit_error_of_exogenous_kept
#print axioms MeasuredMember.record_error_at_aligned_reference

end Hilbert16.CleanRoom
