import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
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
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PhysicalAxisOnClock
import Hilbert16.CleanRoom.Tools.PhysicalPromotionCenter
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionChosenPhysicalMember
import Hilbert16.CleanRoom.Tools.PromotionOriginalLimit
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # The negligible-center promotion from one calibrated member

The exact and inherited negligible modes follow from the original
Taylor limit. In the visible mode one calibrated quantitative lower
member at the prescribed residual and the fixed conditioning powers
suffices for the corrected lift and its all-order terminal controls.
Source: `05-elimination.tex:836–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Set Filter LiftRequest Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}

namespace PromotionCall

variable (Q : PromotionCall origin)

/-- The measured lower assertion on the physically calibrated
reference supplies one member at the precision determined by its
fixed conditioning powers. Its lower exponent and ordinary unit
are read by restriction of that same physical width. -/
def CalibratedVisibleMember : Prop :=
  ∃ (H : Q.PhysicalCenter), PhysicalCenter.HasAxis Q H ∧
    ∃ (I J D : Endpoint origin.prepared) (r : ℕ) (C : Segment H.lower J D) (L : Layout C 1 r)
      (R : LiftRequest H.ambient I L) (d a : ℕ) (c : Space a) (p : Promotion a I.m I.k)
      (ξ : Fin 1) (old : Powers) (member : ℕ) (hits : C.Hits) (w : StageWidth J),
      R.retention.LiteralStart R.clock ∧ R.mode = .promotion d c p ξ ∧ R.Moderate old 2 ∧ R.SchurAt old 3 member ∧
      promotionThreshold old 2 ≤ member ∧ R.Calibrated ∧ R.CalibratedAt (promotionThreshold old 2+1) ∧
      (∀ x ∈ J.field.core.realDomain, w.current J x = R.width.current I (I.inputAt J R.augmented.2.2.2.1 x)) ∧
      ∀ x ∈ D.field.core.realDomain,
        0 < w.current J (C.atStart x) ∧ |(D.slots (C.outputSlot (PhysicalCenter.slot Q H) hits.slots)).value x| ≤
          (w.current J (C.atStart x)) ^ (1*(2*Q.multiple))

/-- The fixed physical reference and sufficiently precise measured
lower member give the visible output in the original coordinates. -/
theorem visible_of_calibrated_member (negligible : FloorNegligible Q.θ (Q.Z.samples Q.j))
    (member : Q.CalibratedVisibleMember) : VisibleOutput Q.X Q.i := by
  obtain ⟨H,axis,I,J,D,r,C,L,R,d,a,c,p,ξ,old,prec,hits,w,literal,mode,moderate,schur,threshold,cal,exactCal,width,field⟩ := member
  exact Q.visible_of_chosen_physical_member negligible (order := 2) (accuracy := 1) H axis R literal mode moderate schur threshold cal exactCal hits w width field

end PromotionCall

/-- Complete the three modes of promotion once the visible mode's
calibrated lower member is supplied. -/
theorem promote_of_calibrated_member (insert : InsertFloor origin.prepared) (room : InitialRoom origin.prepared)
    (visibleMember : ∀ (Q : PromotionCall origin) (δ : NumericalWidth), Q.mode = .visible δ →
      CoarseOutput Q.Z Q.j Q.θ → Q.CalibratedVisibleMember) : Promote origin := by
  intro available X i r mode large active Z j l s w θ center negligible coarse transverse
  let Q : PromotionCall origin := ⟨X,i,r,mode,available,large,active,Z,j,l,s,w,θ,center,transverse⟩
  by_cases vis : ∃ δ, Q.mode = .visible δ
  · obtain ⟨δ,eq⟩ := vis
    have result := Q.visible_of_calibrated_member negligible (visibleMember Q δ eq coarse)
    change answer Q.X Q.i Q.mode
    rw [eq]
    exact result
  · exact Q.answer_nonvisible negligible insert room (fun δ eq => vis ⟨δ,eq⟩)

#print axioms PromotionCall.visible_of_calibrated_member
#print axioms promote_of_calibrated_member

end Hilbert16.CleanRoom.InductionCases
