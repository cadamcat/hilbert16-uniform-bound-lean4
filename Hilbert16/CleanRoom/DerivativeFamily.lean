import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneAvailability
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardFrames
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.LocalElimination.TestLaws
/-! # The source frame and selected derivative tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates
open Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))


variable {r : ℝ} {R Q : PacketRequest m n k b}
  (S : SelectedHistoryFamily (derivativeMonotoneAvailability (factorDatum C law i) (derivativeConstruction C law i) (derivative_prepared_words C law i) (derivative_prepared_coverage C law i)) r R)
  (U : SelectedHistoryFamily (factorDatum C law i).availability r Q)
  (image : U.ImageAlong DerivativeMonotoneHistory.baseHistory S)

include image in
/-- Each selected derivative test is precisely its weakened source
test. Only the finite demands change.
Source: `03-separation.tex:91–112`, `04-calculus.tex:95–109,356–402`. -/
theorem derivative_test_eq (ref : R.Refines Q) (q : ℕ) :
    S.family.test q = (U.family.test q).weaken ref := by
  let h := S.history q
  have base : h.baseHistory = U.history q := image.1 q
  have req : ((factorDatum C law i).availability.state h.baseHistory).request = Q :=
    (congrArg (fun x => ((factorDatum C law i).availability.state x).request) base).trans (U.request q)
  have old : HEq (((factorDatum C law i).availability.state h.baseHistory).family.test ()) (U.family.test q) := by
    rw [base]
    exact U.tests q
  exact eq_of_heq ((S.tests q).symm.trans (PacketTest.weaken_heq req (S.request q) old
    (PacketRequest.overlay_refines_right (((derivativeConstruction C law i).evaluationMap.refines _).trans h.prep_refines)) ref))

include image in
theorem derivative_mark_eq (q : ℕ) :
    (S.evaluation q).lift = (U.evaluation q).lift := by
  let h := S.history q
  have base : h.baseHistory = U.history q := image.1 q
  refine (S.lifts q).symm.trans ?_
  exact ((derivativeConstruction C law i).evaluationMap.evaluateOverlay_lift h.prep_refines
    (((factorDatum C law i).availability.state h.baseHistory).evaluation ())).trans
      ((congrArg (fun x => (((factorDatum C law i).availability.state x).evaluation ()).lift) base).trans
        (U.lifts q))

include image in
theorem derivative_frame :
    let ρ := (S.history 0).request
    R = (derivativeMonotoneRaised (factorDatum C law i) (derivativeConstruction C law i) ρ).overlay Q ∧
    ((derivativeConstruction C law i).evaluationMap.prepare (derivativeMonotoneRaised (factorDatum C law i) (derivativeConstruction C law i) ρ)).Refines Q ∧
    Q.retainedJoins = ρ.retainedJoins ∧ R.Refines Q := by
  have later : LaterRequestExtension R R :=
    ⟨R.refines_refl,fun _ _ => le_rfl,fun _ h => h,le_rfl,le_rfl,
      fun _ h h' => (h' h).elim,fun _ h _ => h⟩
  obtain ⟨eq,ref,join,_⟩ := rebase_frame (factorDatum C law i) (derivativeConstruction C law i) (derivative_prepared_words C law i) (derivative_prepared_coverage C law i) S U image later
  refine ⟨eq,ref,join,?_⟩
  rw [eq]
  exact PacketRequest.overlay_refines_right (((derivativeConstruction C law i).evaluationMap.refines _).trans ref)

/-- Growth is indexed by the requested items. The smaller request
can read their bounds even when its numerical parameters differ.
Source: `03-separation.tex:93–103`, `04-calculus.tex:245–313`. -/
theorem source_label_growth (cert : U.LabelGrowth (factorDatum C law i).uniform_forward_anchors.growthBound)
    (L : PacketRequest m n k b) (le : L.Refines Q) :
    PacketLabelGrowth U.family U.evaluation L ((factorDatum C law i).uniform_forward_anchors.growthBound L) := by
  have sub : (withGrowthShape Q L).GrowthExtension Q :=
    withGrowthShape_growthExtension le.1 le.2.2.2.1 le.2.2.2.2.2.2.1 le.2.2.1
  have shape := withGrowthShape_same Q L
  have growth := cert _ sub
  rw [(factorDatum C law i).uniform_forward_anchors.growthBound_sameShape _ _ shape] at growth
  exact labelGrowth_of_sameShape
    ⟨shape.1.symm,shape.2.1.symm,shape.2.2.1.symm,shape.2.2.2.symm⟩ growth

#print axioms derivative_test_eq
#print axioms derivative_mark_eq
#print axioms derivative_frame
#print axioms source_label_growth

end Hilbert16.CleanRoom.Calculation
