import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPolynomialMember
import Hilbert16.FramePolynomial.BackgroundItems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.PayloadLibraryEndpointRooms.SourceFit
import Hilbert16.FramePolynomial.Pending.PayloadLibraryEndpointRooms.SourceRetention
import Hilbert16.FramePolynomial.Pending.SourceItemPlanFit
import Hilbert16.FramePolynomial.SourceItemCore
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolySourceRoomFit
import Hilbert16.PacketCalculus.PolyItems
/-! # The ordinary room of the operands of a polynomial at later demands

An ordinary room which fits the later demands of a polynomial fits the later demands of its context and of its inputs,
and lies in the room of the prepared source. The room of an earlier answer has paid the earlier source.
Source: `03-separation.tex:91–112,142–147,1146–1162`; `04-calculus.tex:34–77,95–158,245–313`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus Hilbert16.OrdinaryPacketPackages

open private ordinaryRoomFits_poly_of_frame from Hilbert16.FramePolynomial.Pending.PayloadLibraryEndpointRooms.SourceRetention

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {X : PacketTuple C s} {p : PacketPolynomial s} {G : Fin s → PacketRequest m n k b → ℝ}
  {G₀ : PacketRequest m n k b → ℝ} {R S B : PacketRequest m n k b} {room : OrdinaryRoom n b}

/-- The prepared demand of a polynomial contains its own demand. -/
theorem refines_frameJoint (X : PacketTuple C s) (p : PacketPolynomial s) (G : Fin s → PacketRequest m n k b → ℝ)
    (G₀ : PacketRequest m n k b → ℝ) (R : PacketRequest m n k b) : R.Refines (frameJointRequest X p G G₀ R) :=
  (refines_inputSource X p R).trans (frameJointRequest_refines_source X p G G₀ R)

/-- The later demand of a polynomial, closed under the uses of its children, in the ordinary room of the caller.
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:46–57,95–158`. -/
def polynomialNext (X : PacketTuple C s) (p : PacketPolynomial s) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (fittedSourcePlan (framePolyCore X p) R 1 one_pos).working.withRoom R.ordinary

theorem polynomialNext_refines (X : PacketTuple C s) (p : PacketPolynomial s) (R : PacketRequest m n k b) :
    R.Refines (polynomialNext X p R) := by
  obtain ⟨c, d⟩ := refines_iff.mp (fittedSourcePlan (framePolyCore X p) R 1 one_pos).refines
  exact refines_iff.mpr ⟨⟨c.joins, c.side, c.angle, c.jet, c.taylor, c.backstep, subset_rfl, subset_rfl⟩,
    ⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩⟩

theorem polynomialNext_closed (X : PacketTuple C s) (p : PacketPolynomial s) (R : PacketRequest m n k b) :
    ClosedDemands (framePolyCore X p) (polynomialNext X p R) :=
  closedDemands_plan (framePolyCore X p) R R.ordinary

/-- The generated uses of a polynomial read domains which its later demands already list.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77,95–127,245–313`. -/
theorem polynomialNext_fits (closed : ClosedDemands (framePolyCore X p) R)
    (fit : OrdinaryRoomFits (framePolyCore X p) (R.withRoom room) S) :
    OrdinaryRoomFits (framePolyCore X p) (R.withRoom room) (polynomialNext X p S) := by
  have plan := (refines_iff.mp (fittedSourcePlan (framePolyCore X p) R 1 one_pos).refines).2
  have wider : OrdinaryRoomFits (framePolyCore X p)
      ((fittedSourcePlan (framePolyCore X p) R 1 one_pos).working.overlay (R.withRoom room)) S :=
    fits_base fit ⟨plan.labels, plan.words, plan.uses, plan.transitions, subset_rfl, fun _ h => h⟩ subset_rfl
  have full : OrdinaryRoomFits (framePolyCore X p)
      ((fittedSourcePlan (framePolyCore X p) R 1 one_pos).working.overlay (R.withRoom room))
      (fittedSourcePlan (framePolyCore X p) S 1 one_pos).working := by
    have core : ∃ C₀ : PacketCore Tag F n b, framePolyCore X p = frameSourceItemCore C₀ := by
      unfold framePolyCore
      exact ⟨_, rfl⟩
    obtain ⟨C₀, core⟩ := core
    rw [core] at wider ⊢
    exact frameSourceItemCore_plan_fit C₀ R S (R.withRoom room) wider
  exact fits_base full ⟨closed.labels, subset_rfl, closed.uses, fun _ h => h, subset_rfl, fun _ h => h⟩ subset_rfl

section Later

variable (contextPaid : (frameJointRequest X p G G₀ R).Refines B)
  (smaller : room.smaller ⊆ B.ordinary.smaller) (larger : room.larger ⊆ B.ordinary.larger)
  (fit : OrdinaryRoomFits (framePolyCore X p) (R.withRoom room) S)

include contextPaid smaller larger fit

private theorem operandFacts : OrdinaryRoomFits (framePolyCore X p) (R.overlay (B.withRoom room)) S ∧
    (frameBackgroundSourceRequest C (polyOrdinarySourceRequest X p (polyTransitionClosure X p R))).Refines
      (B.withRoom room) := by
  have inside := (refines_iff.mp ((refines_frameJoint X p G G₀ R).trans contextPaid)).2
  exact ⟨fits_base fit ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, inside.normalizations, inside.named⟩ subset_rfl,
    refines_withRoom ((frameJointRequest_refines_background X p G G₀ R).trans contextPaid) smaller larger⟩

/-- The room fits the full prepared demand of the context.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:46–77,95–127,280–313`. -/
theorem contextDemand_fits : OrdinaryRoomFits C (B.withRoom room) (frameJointRequest X p G G₀ S) := by
  obtain ⟨fits, paid⟩ := operandFacts contextPaid smaller larger fit
  exact payloadSourcePreparation_roomFit X p R S (B.withRoom room) fits paid

/-- The room lies in the room of the prepared demand.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,95–109`. -/
theorem sourceRoom_keeps (inner : room.smaller ⊆ S.ordinary.smaller) (outer : room.larger ⊆ S.ordinary.larger) :
    room.smaller ⊆ (frameJointRequest X p G G₀ S).ordinary.smaller ∧
      room.larger ⊆ (frameJointRequest X p G G₀ S).ordinary.larger := by
  obtain ⟨fits, paid⟩ := operandFacts contextPaid smaller larger fit
  exact payloadSourcePreparation_keepsIn X p R S (B.withRoom room) inner outer fits paid

end Later

/-- The room fits the sources of the polynomial on every input.
Source: `03-separation.tex:91–98,106–112,1146–1162`; `04-calculus.tex:46–77,95–127,245–313`. -/
theorem inputDemand_fits (inputPaid : (inputSource X p R).Refines B) (later : R.Refines S)
    (smaller : room.smaller ⊆ B.ordinary.smaller) (larger : room.larger ⊆ B.ordinary.larger)
    (fit : OrdinaryRoomFits (framePolyCore X p) (R.withRoom room) S) (i : Fin s) :
    OrdinaryRoomFits (X.core i) (B.withRoom room) (inputSource X p S) := by
  have inside := (refines_iff.mp ((refines_inputSource X p R).trans inputPaid)).2
  have base : X.core i ∈ polyBaseCores X := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  exact (polySource_roomFit X p base).prepare_roomFits R S (B.withRoom room) later
    (ordinaryRoomFits_poly_of_frame X p
      (fits_base fit ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, inside.normalizations, inside.named⟩ subset_rfl))
    (refines_withRoom inputPaid smaller larger)

#print axioms polynomialNext_fits
#print axioms contextDemand_fits
#print axioms sourceRoom_keeps
#print axioms inputDemand_fits

end Hilbert16.CleanRoom.JointGrowth
