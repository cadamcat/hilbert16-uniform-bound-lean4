import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayLaterStep
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.ForwardGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Paths
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
/-! # Path availability for an interpolated polynomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceDemand Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (law : ComplexDatumLaw C)
  (reads : ∀ i, PreparationReadsWords (maps i).prepare)
  {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (law.choose.plan Q).working ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}
  {items : List (PacketAtom C)} {points : ι → ℂ} {cost : ComplexPathLiftControl}
  (L : ComplexPacketLiftFamily (D := law.choose) (R := Q) A E items points cost)
  (held : LiftedPrefix L)

/-- Lift the exact source state at the prescribed request,
including the cap restrictions in the selected control demand.
Source: `04-calculus.tex:46–77,223–241,288–313`. -/
def initial (R : PacketRequest m n k b) (history : L.supply.History)
    (req : (L.supply.state history).request = (sourcePlan X maps p law R).working) :
    paths X maps p law L := by
  let src := polyDemandCapture X p law.choose R
  refine ⟨(src,history),?_,?_,listsFixedZeros_polyControlWorking X p _ (withUniformCaps R 1 zero_lt_one)⟩
  · change ((mapping X maps p).prepare (raised X maps p law R)).Refines (L.supply.state history).request
    rw [req]
    exact prepared X maps p law R
  · change (L.supply.state history).request.retainedJoins = src.retainedJoins
    rw [req]
    exact (law.choose.availability.initial_joins _).trans (input_controls X maps p law R).1

theorem initial_spec (R : PacketRequest m n k b) (history : L.supply.History)
    (req : (L.supply.state history).request = (sourcePlan X maps p law R).working)
    (t : PacketTest F n b (sourcePlan X maps p law R).working)
    (test : HEq ((L.supply.state history).family.test ()) t) :
    let x := state X maps p law L (initial X maps p law L R history req) held
    x.request = (plan X maps p law R).working ∧
    HEq (x.family.test ()) (t.weaken (to_source X maps p law R)) ∧
    (x.evaluation ()).lift = ((L.supply.state history).evaluation ()).lift := by
  let z := initial X maps p law L R history req
  have eq : work X maps p law L z = (plan X maps p law R).working := by
    change (raised X maps p law R).overlay (L.supply.state history).request = _
    rw [req]
    rfl
  exact ⟨eq,PacketTest.weaken_heq req eq test
    (PacketRequest.overlay_refines_right (((mapping X maps p).refines _).trans z.property.1)) _,
    (mapping X maps p).evaluateOverlay_lift z.property.1 ((L.supply.state history).evaluation ())⟩

/-- All future demands are met on the chosen original paths.
For new real anchors use this same supply's independent tests
with exactly the old preparations.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:223–241,288–313`. -/
def supply : PacketPathSupply (polyOrdinaryTerminalCore X p) (datum X maps p law reads) where
  History := paths X maps p law L
  state z := state X maps p law L z held
  free_rules z := L.supply.free_rules z.val.2
  next := nextPath X maps p law reads L
  requested z R ext kept := PacketRequest.overlay_refines_left (polyDemand_refines R)
    (((mapping X maps p).refines _).trans (nextPath X maps p law reads L z R ext kept).property.1)
  compatible z R ext kept := LaterRequestExtension.overlay_step ext
    (L.supply.compatible z.val.2 _ (later X maps p law L z R ext) (advanceHeld X maps p law reads L z R kept))
    (polyDemand_refines R) (fun _ ht _ => ht)
  initial_joins := (datum X maps p law reads).availability.initial_joins
  extension_joins z R ext kept := (nextPath X maps p law reads L z R ext kept).property.2.1
  clock_expression z := L.supply.clock_expression z.val.2
  gap_expressions z := L.supply.gap_expressions z.val.2
  same_path z R ext kept := L.supply.same_path z.val.2 _ (later X maps p law L z R ext) (advanceHeld X maps p law reads L z R kept)
  anchor z R ext kept := L.supply.anchor z.val.2 _ (later X maps p law L z R ext) (advanceHeld X maps p law reads L z R kept)
  lifts z R ext kept := by
    have liftEq (path : paths X maps p law L) :
        ((state X maps p law L path held).evaluation ()).lift = ((L.supply.state path.val.2).evaluation ()).lift :=
      (mapping X maps p).evaluateOverlay_lift path.property.1 ((L.supply.state path.val.2).evaluation ())
    exact (liftEq (nextPath X maps p law reads L z R ext kept)).trans
      ((L.supply.lifts z.val.2 _ (later X maps p law L z R ext) (advanceHeld X maps p law reads L z R kept)).trans (liftEq z).symm)
  joins z R ext kept s j hj := by
    have room (path : paths X maps p law L) :
        ((state X maps p law L path held).family.test ()).geometry.room s j =
          ((L.supply.state path.val.2).family.test ()).geometry.room s j :=
      ((L.supply.state path.val.2).family.test ()).weaken_room_of_backstep
        (PacketRequest.refines_refl _) rfl s j
    simp only [room]
    exact L.supply.joins z.val.2 _ (later X maps p law L z R ext) (advanceHeld X maps p law reads L z R kept) s j hj
  join_collars z R ext kept s j hj := by
    have room (path : paths X maps p law L) :
        ((state X maps p law L path held).family.test ()).geometry.room s j =
          ((L.supply.state path.val.2).family.test ()).geometry.room s j :=
      ((L.supply.state path.val.2).family.test ()).weaken_room_of_backstep
        (PacketRequest.refines_refl _) rfl s j
    simp only [room]
    exact L.supply.join_collars z.val.2 _ (later X maps p law L z R ext) (advanceHeld X maps p law reads L z R kept) s j hj
  collar_window z R ext kept :=
    (((polyOrdinaryEvaluationMap (polySourceTuple X maps) p).controlsLoose
      R).collarWindowConstant).symm.le.trans
        (L.supply.collar_window z.val.2 _ (later X maps p law L z R ext) (advanceHeld X maps p law reads L z R kept))
  through_anchors R targets := by
    let P := (polyOrdinaryCentralOperation X p).restriction
    let M := mapping X maps p
    let S := raised X maps p law R
    let h := prepared X maps p law R
    obtain ⟨tests,history,realizes⟩ := L.supply.through_anchors (demand X maps p law R)
      (targets.ofRestrictionSmaller P (show (plan X maps p law R).working.ordinary.smaller ⊆
        (sourcePlan X maps p law R).working.ordinary.smaller from Set.Subset.rfl))
    refine ⟨IndependentAnchorTests.ofOverlayLooseMap (S := S) P M h tests M.coverage,
      fun a => initial X maps p law L R (history a) (realizes a).1,fun a => ?_⟩
    obtain ⟨eq,same,agree⟩ := initial_spec X maps p law L held R (history a) (realizes a).1
      (tests.family.test a) (realizes a).2.1
    exact ⟨eq,same,agree.trans ((realizes a).2.2.trans
      (M.evaluateOverlay_lift h (tests.evaluation a)).symm)⟩

theorem supply_growth :
    AvailabilityLabelGrowth (supply X maps p law reads L held) (datum X maps p law reads).uniform_forward_anchors.growthBound := by
  intro z R le
  change paths X maps p law L at z
  let old := L.supply.state z.val.2
  exact polynomialForward_labelGrowth X maps p law.choose
    z.property.1 old.family old.evaluation (held.growth z.val.2) R le

#print axioms initial_spec
#print axioms supply
#print axioms supply_growth

end Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
