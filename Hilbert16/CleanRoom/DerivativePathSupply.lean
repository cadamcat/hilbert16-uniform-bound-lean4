import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayLaterStep
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.DerivativePaths
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
/-! # Derivative continuation of every interpolated history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates
open Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))
  {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (operandPlan C law i Q).working ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}
  {atoms : List (PacketAtom C)}
  {points : ι → ℂ} {cost : ComplexPathLiftControl}
  (L : ComplexPacketLiftFamily (D := factorDatum C law i) (R := derivativeDemand C law i Q)
    A E atoms points cost)

  (held : LiftedPrefix L)

/-- A state on the original working request lifts to a state on
the derivative's overlay. The test itself and all determinations
are transported together.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:223–241,288–310,356–402`. -/
def pathInitial (R : PacketRequest m n k b) (h : L.supply.History)
    (req : (L.supply.state h).request = (operandPlan C law i R).working) :
    derivativePaths C law i L :=
  ⟨(R,h), by
    change (derivativeDemand C law i R).Refines (L.supply.state h).request
    rw [req]
    exact (operandPlan C law i R).refines,
    by
      change (L.supply.state h).request.retainedJoins = R.retainedJoins
      rw [req]
      exact (L.supply.initial_joins _).trans
        (derivativeMonotonePrepared_controlsLoose (derivativeConstruction C law i) R).retainedJoins⟩

theorem pathInitial_spec (R : PacketRequest m n k b) (h : L.supply.History)
    (req : (L.supply.state h).request = (operandPlan C law i R).working)
    (t : PacketTest F n b (operandPlan C law i R).working)
    (test : HEq ((L.supply.state h).family.test ()) t) :
    let s := pathState C law i L (pathInitial C law i L R h req) held
    s.request = ((derivativeDatum C law i).plan R).working ∧
    HEq (s.family.test ()) (t.weaken (derivative_inputs C law i R)) ∧
    (s.evaluation ()).lift = ((L.supply.state h).evaluation ()).lift := by
  let D := factorDatum C law i
  let K := derivativeConstruction C law i
  let z := pathInitial C law i L R h req
  have work : pathWorking C law i L z = ((derivativeDatum C law i).plan R).working := by
    change (derivativeMonotoneRaised D K R).overlay (L.supply.state h).request = _
    rw [req]
    rfl
  let prep := pathPrepared C law i L z
  exact ⟨work, PacketTest.weaken_heq req work test
      (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans prep)) _,
    K.evaluationMap.evaluateOverlay_lift prep ((L.supply.state h).evaluation ())⟩

/-- Continuation uses the next original history at the enlarged
demand. For every set of new real anchors use this same supply's
anchor histories and the derivative overlay on them.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:223–241,288–310,356–402`. -/
def derivativePathSupply : PacketPathSupply (derivativeConstruction C law i).core
    (derivativeDatum C law i) where
  History := derivativePaths C law i L
  state z := pathState C law i L z held
  free_rules z := L.supply.free_rules z.val.2
  next := pathNext C law i L
  requested z R hr words := PacketRequest.overlay_refines_left
    (derivativeMonotoneRaised_refines (factorDatum C law i) (derivativeConstruction C law i) R)
    (((derivativeConstruction C law i).evaluationMap.refines _).trans
      (pathPrepared C law i L (pathNext C law i L z R hr words)))
  compatible z R hr words := LaterRequestExtension.overlay_step hr
    (L.supply.compatible z.val.2 _ (pathLater C law i L z R hr) (pathNext_heldDemandsKept C law i L z R words))
    (derivativeMonotoneRaised_refines (factorDatum C law i) (derivativeConstruction C law i) R)
    (fun _ ht _ => ht)
  initial_joins := (derivativeDatum C law i).availability.initial_joins
  extension_joins z R hr words := (pathNext C law i L z R hr words).property.2
  clock_expression z := L.supply.clock_expression z.val.2
  gap_expressions z := L.supply.gap_expressions z.val.2
  same_path z R hr words :=
    L.supply.same_path z.val.2 _ (pathLater C law i L z R hr)
      (pathNext_heldDemandsKept C law i L z R words)
  anchor z R hr words :=
    L.supply.anchor z.val.2 _ (pathLater C law i L z R hr)
      (pathNext_heldDemandsKept C law i L z R words)
  lifts z R hr words := by
    change ((derivativeConstruction C law i).evaluationMap.evaluateOverlay _ _).lift =
      ((derivativeConstruction C law i).evaluationMap.evaluateOverlay _ _).lift
    rw [LooseEvaluationMap.evaluateOverlay_lift,LooseEvaluationMap.evaluateOverlay_lift]
    exact L.supply.lifts z.val.2 _ (pathLater C law i L z R hr) (pathNext_heldDemandsKept C law i L z R words)
  joins z R hr words s j hj := by
    have room (p : derivativePaths C law i L) :
        ((pathState C law i L p held).family.test ()).geometry.room s j =
          ((L.supply.state p.val.2).family.test ()).geometry.room s j :=
      ((L.supply.state p.val.2).family.test ()).weaken_room_of_backstep
        (PacketRequest.refines_refl _) rfl s j
    simp only [room]
    exact L.supply.joins z.val.2 _ (pathLater C law i L z R hr)
      (pathNext_heldDemandsKept C law i L z R words) s j hj
  join_collars z R hr words s j hj := by
    have room (p : derivativePaths C law i L) :
        ((pathState C law i L p held).family.test ()).geometry.room s j =
          ((L.supply.state p.val.2).family.test ()).geometry.room s j :=
      ((L.supply.state p.val.2).family.test ()).weaken_room_of_backstep
        (PacketRequest.refines_refl _) rfl s j
    simp only [room]
    exact L.supply.join_collars z.val.2 _ (pathLater C law i L z R hr)
      (pathNext_heldDemandsKept C law i L z R words) s j hj
  collar_window z R hr words :=
    ((derivativeMonotonePrepared_controlsLoose (derivativeConstruction C law i) R).collarWindowConstant).symm.le.trans
      (L.supply.collar_window z.val.2 _ (pathLater C law i L z R hr) (pathNext_heldDemandsKept C law i L z R words))
  through_anchors R targets := by
    let D := factorDatum C law i
    let K := derivativeConstruction C law i
    let X := derivativeMonotoneRaised D K R
    let h := derivativeMonotoneForward_refines D K R
    obtain ⟨tests,history,realizes⟩ := L.supply.through_anchors (derivativeDemand C law i R)
      (targets.ofRestrictionSmaller K.restriction
        (show ((derivativeDatum C law i).plan R).working.ordinary.smaller ⊆
          (operandPlan C law i R).working.ordinary.smaller from Set.Subset.rfl))
    refine ⟨IndependentAnchorTests.ofOverlayLooseMap (S := X) K.restriction K.evaluationMap h tests K.evaluationMap.coverage,
      fun a => pathInitial C law i L R (history a) (realizes a).1,fun a => ?_⟩
    obtain ⟨eq,same,agree⟩ := pathInitial_spec C law i L held R (history a) (realizes a).1
      (tests.family.test a) (realizes a).2.1
    exact ⟨eq,same,agree.trans ((realizes a).2.2.trans
      (K.evaluationMap.evaluateOverlay_lift h (tests.evaluation a)).symm)⟩

#print axioms pathInitial_spec
#print axioms derivativePathSupply

end Hilbert16.CleanRoom.Calculation
