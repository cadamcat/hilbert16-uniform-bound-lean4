import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.PhysicalAxisOnClock
import Hilbert16.CleanRoom.Tools.PhysicalPromotionCenter
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalReference
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionPhysicalCenterRetested
import Hilbert16.CleanRoom.Tools.PromotionSectionParentUnique
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.TrackedRegime
/-! # The physical reference before the lower numerical choice

The active lower chart is read at the completed records. The
original transverse coordinate and the actual retained physical
parent are both selected before the numerical residual is chosen.
Source: `05-elimination.tex:636–649,836–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin) {I V : Endpoint origin.prepared} (B : Segment Q.Z I V)

set_option backward.isDefEq.respectTransparency false in
/-- The selected active chart, including the case of an unchanged
initial center, has an actual physical parent with exactly the
prescribed transverse value on the selected reference clock. -/
theorem physical_start_receipt_on_clock (literal : B.retention.LiteralStart B.clock) (reference : ℕ → ℕ) (href : StrictMono reference) :
    ∃ (H : Q.PhysicalCenter) (v a : ℕ → ℕ) (G D : Endpoint origin.prepared)
      (sec : SectionOf G D),
      StrictMono a ∧ v = reference ∘ a ∧ StrictMono v ∧
      H.selection = B.clock ∘ v ∧ PhysicalCenter.HasAxis Q H ∧ I.SelectedFields D v ∧
      (∀ i, |G.anchors.point i sec.transverseIndex| = Q.θ.value (B.clock (v i))) ∧
      (∀ i, G.anchors.point i sec.transverseIndex = Q.w (B.clock (v i))) ∧
      ∃ (U K : Endpoint origin.prepared) (before : K.Earlier I) (old : SectionOf U K)
        (tail : List Instruction), I.instructions = K.instructions ++ tail ∧
        (∀ i ∈ tail, i = .select) ∧ U.SameCalculatedFields G ∧ U.Earlier G := by
  rcases literal with ⟨eq,identity,clock⟩ | ⟨chron,_,_,primitive⟩
  · subst I
    obtain ⟨H,a,ha,time,axis,_⟩ := Q.physical_center_on_clock_axis reference href
    have same : H.selection = B.clock ∘ (reference ∘ a) := by
      rw [clock,Function.id_comp]
      exact time
    refine ⟨H,reference ∘ a,a,H.ambient,H.lower,H.zeroSection,ha,rfl,href.comp ha,same,
      ⟨reference,a,href,ha,time,axis⟩,?_,?_,?_,?_⟩
    · rw [← time]
      exact H.fields
    · intro i
      rw [H.width,congrFun same i,Q.transverse.1]
      rfl
    · intro i
      exact (H.width i).trans (congrArg Q.w (congrFun same i))
    · have hp : 0 < Q.r := by have := Q.large; omega
      obtain ⟨_,_,_,_,_,_,_,_,_,HY,_,_,_,_,_,_,_,_,_,HW,_,_,_,_,_,_,_,_,_,HJ,
        z,a',dim,start,step,pick,axisH,C,sect,Cp,Cst,tick,⟨tail,steps,only⟩,x,track,physical,unchanged,hits⟩ :=
        Q.center.1.physical_reference_receipts hp
      obtain ⟨_,Y,W,J,z',start',step',pick',physical',axis',sect',frame,_,⟨rest,restSteps,restOnly⟩,_⟩ := axis
      let Z := Q.Z.select reference href
      have later : HJ.endpoint.Earlier Z := pick.trans (Q.Z.history.subsequence_earlier reference href)
      have list : Z.instructions = HJ.endpoint.instructions ++ (tail ++ [.select]) := by
        change (Q.Z.history.subsequence reference href).endpoint.instructions = _
        rw [Q.Z.history.subsequence_instructions reference href]
        change Q.Z.instructions ++ [.select] = _
        rw [steps,List.append_assoc]
      have selected : ∀ i ∈ tail ++ [.select], i = .select := by
        intro i hi
        rcases List.mem_append.mp hi with h | h
        · exact only i h
        · simpa using h
      obtain ⟨sameParent,_⟩ := sect'.selected_parent_unique sect pick' later rest (tail ++ [.select]) restSteps list restOnly selected
      refine ⟨HW.endpoint,HJ.endpoint,pick,sect,tail,steps,only,?_⟩
      rw [← sameParent]
      exact ⟨frame,physical'⟩
  · obtain ⟨H,v,G,D,sec,g,axis,hv,⟨a,ha,eq⟩,time,fields,_,_,_,width,parent⟩ :=
      Q.physical_reference_of_retested_lower B.retention chron primitive reference href
    obtain ⟨U,K,before,old,R,tail,steps,only,sameFields,_⟩ := parent
    exact ⟨H,v,a,G,D,sec,ha,eq,hv,time,axis,fields,fun i => (congrArg abs (width i)).trans (Q.transverse.1 _).symm,
      width,U,K,before,old,tail,steps,only,sameFields,R.earlier⟩

/-- The selected physical start without its earlier parent receipt. -/
theorem physical_start_on_clock (literal : B.retention.LiteralStart B.clock) (reference : ℕ → ℕ) (href : StrictMono reference) :
    ∃ (H : Q.PhysicalCenter) (v a : ℕ → ℕ) (G D : Endpoint origin.prepared)
      (sec : SectionOf G D),
      StrictMono a ∧ v = reference ∘ a ∧ StrictMono v ∧
      H.selection = B.clock ∘ v ∧ PhysicalCenter.HasAxis Q H ∧ I.SelectedFields D v ∧
      ∀ i, |G.anchors.point i sec.transverseIndex| = Q.θ.value (B.clock (v i)) := by
  obtain ⟨H,v,a,G,D,sec,ha,eq,hv,time,axis,fields,width,_,_⟩ := Q.physical_start_receipt_on_clock B literal reference href
  exact ⟨H,v,a,G,D,sec,ha,eq,hv,time,axis,fields,width⟩

#print axioms physical_start_receipt_on_clock
#print axioms physical_start_on_clock

end Hilbert16.CleanRoom.InductionCases.PromotionCall
