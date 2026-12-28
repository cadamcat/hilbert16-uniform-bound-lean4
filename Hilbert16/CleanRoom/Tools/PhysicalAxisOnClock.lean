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
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.PhysicalCenterOnClock
import Hilbert16.CleanRoom.Tools.PhysicalPromotionCenter
import Hilbert16.CleanRoom.Tools.PhysicalSelectedAxis
import Hilbert16.CleanRoom.Tools.ProjectSelection
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLiterals
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The complete normalized derivative receipt on the selected clock

The physical ambient chart and its zero section are chosen on the
same selected sequence as the reference floor. The original affine
normalization and the regular derivative replacement are retained as
actual history positions, including the final physical adjustment.
Source: `05-elimination.tex:710–748,836–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin)

/-- The selected derivative axis of the promotion call. -/
abbrev PhysicalCenter.AxisOn (H : Q.PhysicalCenter) (s : ℕ → ℕ) (hs : StrictMono s) (t : ℕ → ℕ) : Prop :=
  ProjectedPhysicalCenter.AxisOn H Q.i Q.r Q.j Q.multiple s hs t

abbrev PhysicalCenter.HasAxis (H : Q.PhysicalCenter) : Prop :=
  ProjectedPhysicalCenter.HasAxis H Q.i Q.r Q.j Q.multiple

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed cofinal selection produces the full physical
axis receipt, with the exact original first-monomial divisor. -/
theorem physical_center_on_clock_axis (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ (H : Q.PhysicalCenter) (t : ℕ → ℕ), StrictMono t ∧ H.selection = s ∘ t ∧ PhysicalCenter.AxisOn Q H s hs t ∧
      ∃ nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero,
        H.segment.literalFactors = [-exponentCoordinates Q.X.m (Q.X.firstExponent Q.i nz)] := by
  have h := (Q.center.1.select s hs).physical_selected_section_axis_receipt (by have := Q.large; omega : 0 < Q.r)
  apply Reached.elim h
  intro U hU
  apply Reached.elim hU
  intro K hK
  obtain ⟨C,t,a,dim,sect,plain,hits,structural,strict,time,fields,width,Y,W,J,z,start,step,pick,physical,axisH,sectionW,frame,input,tail,b,u,dimY,slot,stored,adjusted⟩ := hK
  have pos : sect.transverseIndex = Fin.castAdd U.k (Fin.cast dim.symm (Fin.last a)) := by
    apply Fin.ext
    change K.n = a
    have e := sect.1
    omega
  have select : Q.Z.SelectedFields (Q.Z.select s hs) s := Endpoint.selectedFields_select Q.Z s hs
  let H : Q.PhysicalCenter := ⟨U,K,C,sect,plain,hits,structural,s ∘ t,hs.comp strict,time,select.trans fields,fun q => by
    rw [pos,width]
    rfl⟩
  have literal := physical_prefix_literals C axisH b u stored adjusted
  exact ⟨H,t,strict,rfl,⟨fields,Y,W,J,z,start,step,pick,physical,axisH,sectionW,frame,input,tail,b,u,dimY,slot,stored,adjusted⟩,literal⟩

#print axioms physical_center_on_clock_axis

end Hilbert16.CleanRoom.InductionCases.PromotionCall
