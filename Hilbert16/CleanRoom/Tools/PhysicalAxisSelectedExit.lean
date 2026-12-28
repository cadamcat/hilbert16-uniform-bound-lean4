import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCalibratedVisible
import Hilbert16.CleanRoom.Tools.PromotionChosenPhysicalMember
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.Retest.PrefixSupport
/-! # The visible exit at an actual signed physical section

The selected physical section has the original directional equation
and the literal stored center. Its calibrated ambient lift reads the
signed Taylor limit at the same physical observations.
Source: `05-elimination.tex:383–401,818–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set LiftRequest Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k r order accuracy member : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Z : Endpoint source} {idx : ℕ → ℕ} {wPhysical : ℕ → ℝ}

/-- The selected center's distinguished old slot has the same index
in both calculated field lists. -/
def ProjectedPhysicalCenter.selectedSlot (H : ProjectedPhysicalCenter X Z idx wPhysical)
    (j : Fin (Z.d+1)) : Fin (H.lower.d+1) :=
  ⟨j.val,by
    obtain ⟨_,_,eq,_,_,_⟩ := H.fields
    have count := congrArg Endpoint.d eq.symm
    change H.lower.d = Z.d at count
    rw [count]
    exact j.isLt⟩

private theorem segment_active_of_affine {E : Endpoint source} (C : Segment X X E)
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
set_option maxHeartbeats 6000000 in
/-- The actual calibrated lower member reconstructs the visible
output from the Taylor limit on the selected physical anchors. -/
theorem ProjectedPhysicalCenter.visible_of_calibrated_selection
    (calculus : Packages.FormulaPacketClosure source)
    (H : ProjectedPhysicalCenter X Z idx wPhysical) {i : Fin (X.d+1)} {p : ℕ} {j : Fin (Z.d+1)} {l : ℕ}
    (axisReceipt : H.HasAxis i p j l) (large : 1 < p) (lpos : 0 < l)
    (multiple : ∀ t, 1 ≤ t → t ≤ p → t ∣ l)
    (small : Tendsto (wPhysical ∘ H.selection) atTop (𝓝 0))
    (nz : ¬ (X.slots i).core.tree.array.IsZero) {c : ℝ} (hc : c ≠ 0)
    (limit : Tendsto (fun a => (X.samples i (H.segment.index a) / X.leadingSize i nz (H.segment.index a)) /
      (wPhysical (H.selection a))^p) atTop (𝓝 c))
    {I J D : Endpoint source} {C : Segment H.lower J D} {L : Layout C 1 r}
    (R : LiftRequest H.ambient I L) {d a : ℕ} {b' : Space a} {q : Promotion a I.m I.k} {ξ : Fin 1}
    (literal : R.retention.LiteralStart R.clock)
    (mode : R.mode = .promotion d b' q ξ) {old : Powers}
    (moderate : R.Moderate old order) (schur : R.SchurAt old (max order 2+1) member)
    (threshold : promotionThreshold old order ≤ member)
    (cal : R.Calibrated) (calAt : R.CalibratedAt (promotionThreshold old order+accuracy))
    (hits : C.Hits) (w : StageWidth J)
    (width : ∀ x ∈ J.field.core.realDomain,
      w.current J x = R.width.current I (I.inputAt J R.augmented.2.2.2.1 x))
    (field : ∀ x ∈ D.field.core.realDomain,
      0 < w.current J (C.atStart x) ∧ |(D.slots (C.outputSlot (H.selectedSlot j) hits.slots)).value x| ≤
        (w.current J (C.atStart x)) ^ (1*(2*l))) : VisibleOutput X i := by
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
        [.absorb (X.division i nz),.affine X.b c L] ++
        [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
        Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last J₀.n))^[p-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J₀.n+1) Y.m Y.k)) ++ [.select,.select,.adjust] := by
      apply List.append_cancel_left (as := X.instructions)
      rw [B.expands,adjusted,stored,normalize]
      simp only [List.append_assoc]
    exact segment_active_of_affine B (linear := L) (u := X.b) (v := c) (by rw [split]; simp)
  let slot : Fin ((Z.select s hs).d+1) := ⟨j.val,j.isLt⟩
  have widthRef (a : ℕ) : HW.endpoint.anchors.point a R.center.transverseIndex = (wPhysical ∘ selection) (id a) := transverse a
  exact visible_of_calibrated_physical_axis calculus i p l large lpos multiple B.index (wPhysical ∘ selection) small nz hc limit
    HW HZ R physical physicalInput sect pick tail steps only axisH b u dim slot jSlot start stored adjusted
    B bh plain active structural id strictMono_id rfl widthRef literal mode moderate schur threshold cal calAt hits w width field

#print axioms ProjectedPhysicalCenter.visible_of_calibrated_selection

end Hilbert16.CleanRoom.InductionCases
