import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PhysicalAxisOnClock
import Hilbert16.CleanRoom.Tools.PhysicalPromotionCenter
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCalibratedVisible
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.Retest.PrefixSupport
/-! # The lift on the chosen physical center

The selected physical center retains the original derivative axis.
Read the actual even-sum slot on its immediate zero section and
apply the corrected lift there. Source:
`05-elimination.tex:233–245,710–748,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall

open Filter Set LiftRequest Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k r order accuracy member : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin)

/-- The selected section has the same distinguished even-sum slot
as the original projected center. -/
def PhysicalCenter.slot (H : Q.PhysicalCenter) : Fin (H.lower.d+1) :=
  ⟨Q.j.val,by
    obtain ⟨_,_,eq,_,_,_⟩ := H.fields
    have count := congrArg Endpoint.d eq.symm
    change H.lower.d = Q.Z.d at count
    rw [count]
    exact Q.j.isLt⟩

private theorem segment_active_of_affine {X E : Endpoint origin.prepared} (C : Segment X X E)
    {a : ℕ} {u v : Space a} {linear : Space a ≃L[ℝ] Space a}
    (mem : Instruction.affine u v linear ∈ C.changes.flatMap Change.instructions) : 0 < C.shape.length := by
  by_contra! h
  have empty : C.shape = [] := List.length_eq_zero_iff.mp (by omega)
  obtain ⟨c,hc,step⟩ := List.mem_flatMap.mp mem
  have no : c.shape = none := by
    cases e : c.shape with
    | none => rfl
    | some sh =>
      have hit : sh ∈ C.shape := List.mem_filterMap.mpr ⟨c,hc,e⟩
      rw [empty] at hit
      exact (List.not_mem_nil hit).elim
  obtain ⟨i,eq,keeps⟩ : ∃ i, c.instructions = [i] ∧ i.keepsInputs := by
    cases c <;> simp [Change.shape] at no <;> exact ⟨_,rfl,trivial⟩
  rw [eq,List.mem_singleton] at step
  rw [← step] at keeps
  exact keeps

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
/-- The selected physical center and any actual calibrated lower
member at its required field tolerance supply the visible output. -/
theorem visible_of_chosen_physical_member (negligible : FloorNegligible Q.θ (Q.Z.samples Q.j))
    (H : Q.PhysicalCenter) (axisReceipt : PhysicalCenter.HasAxis Q H)
    {I J D : Endpoint origin.prepared} {C : Segment H.lower J D} {L : Layout C 1 r}
    (R : LiftRequest H.ambient I L) {d a : ℕ} {c : Space a} {p : Promotion a I.m I.k} {ξ : Fin 1}
    (literal : R.retention.LiteralStart R.clock) (mode : R.mode = .promotion d c p ξ) {old : Powers}
    (moderate : R.Moderate old order) (schur : R.SchurAt old (max order 2+1) member)
    (threshold : promotionThreshold old order ≤ member)
    (cal : R.Calibrated) (calAt : R.CalibratedAt (promotionThreshold old order+accuracy))
    (hits : C.Hits) (w : StageWidth J)
    (width : ∀ x ∈ J.field.core.realDomain,
      w.current J x = R.width.current I (I.inputAt J R.augmented.2.2.2.1 x))
    (field : ∀ x ∈ D.field.core.realDomain,
      0 < w.current J (C.atStart x) ∧ |(D.slots (C.outputSlot (PhysicalCenter.slot Q H) hits.slots)).value x| ≤
        (w.current J (C.atStart x)) ^ (1*(2*Q.multiple))) : VisibleOutput Q.X Q.i := by
  obtain ⟨s,t,hs,ht,eq,receipt⟩ := axisReceipt
  obtain ⟨fields,Y,W,J₀,z,start,step,pick,physical,axisH,sect,frame,input,⟨tail,steps,only⟩,b,u,dim,jSlot,stored,adjusted⟩ := receipt
  rcases H with ⟨ambient,lower,B,zero,plain,bh,structural,selection,strict,time,selected,transverse⟩
  dsimp only at frame fields physical adjusted input
  obtain ⟨BW,HW,rfl⟩ := frame
  obtain ⟨BZ,HZ,rfl,_,_,_⟩ := fields
  have physicalInput : W.inputAt HW.endpoint physical = id := eq_of_heq input
  have active : 0 < B.shape.length := by
    obtain ⟨_,_,_,_,nz,c,L,normalize⟩ := axisH
    have split : B.changes.flatMap Change.instructions =
        [.absorb (Q.X.division Q.i nz),.affine Q.X.b c L] ++
        [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z Q.r Q.multiple (Q.r-1))] ++
        Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last J₀.n))^[Q.r-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J₀.n+1) Y.m Y.k)) ++ [.select,.select,.adjust] := by
      apply List.append_cancel_left (as := Q.X.instructions)
      rw [B.expands,adjusted,stored,normalize]
      simp only [List.append_assoc]
    exact segment_active_of_affine (origin := origin) B (linear := L) (u := Q.X.b) (v := c) (by rw [split]; simp)
  let j : Fin ((Q.Z.select s hs).d+1) := ⟨Q.j.val,Q.j.isLt⟩
  have jEq : j.val = Y.d+1 := jSlot
  have widthRef (a : ℕ) : HW.endpoint.anchors.point a R.center.transverseIndex = Q.w (selection a) := transverse a
  exact Q.visible_of_calibrated_axis_member negligible HW HZ R physical physicalInput sect pick tail steps only axisH b u dim j jEq start stored adjusted
    B bh plain active structural selection strict time widthRef literal mode moderate schur threshold cal calAt hits w width field

#print axioms visible_of_chosen_physical_member

end Hilbert16.CleanRoom.InductionCases.PromotionCall
