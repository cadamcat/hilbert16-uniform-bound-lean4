import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.CleanRoom.ConstantPaths
import Hilbert16.CleanRoom.ConstantPlan
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.ForwardGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
/-! # Path availability for each interpolated constant -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Constant

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceDemand Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (r : ℝ)
  {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (law.choose.plan Q).working ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}
  {items : List (PacketAtom C)} {points : ι → ℂ} {cost : ComplexPathLiftControl}
  (L : ComplexPacketLiftFamily (D := law.choose) (R := Q) A E items points cost)
  (held : LiftedPrefix L)

/-- Lift the exact source state at the prescribed request,
including the cap restrictions in the selected control demand.
Source: `04-calculus.tex:46–77,223–241,288–313`. -/
def initial (R : PacketRequest m n k b) (p : L.supply.History)
    (req : (L.supply.state p).request = (sourcePlan C law r R).working) :
    paths C law r L := by
  let src := polyDemandCapture (inputs C) (.constant r) law.choose R
  refine ⟨(src,p),?_,?_⟩
  · change ((mapping C r).prepare (raised C law r R)).Refines (L.supply.state p).request
    rw [req]
    exact prepared C law r R
  · change (L.supply.state p).request.retainedJoins = src.retainedJoins
    rw [req]
    exact (law.choose.availability.initial_joins _).trans (input_controls C law r R).1

theorem initial_spec (R : PacketRequest m n k b) (p : L.supply.History)
    (req : (L.supply.state p).request = (sourcePlan C law r R).working)
    (t : PacketTest F n b (sourcePlan C law r R).working)
    (test : HEq ((L.supply.state p).family.test ()) t) :
    let x := state C law r L (initial C law r L R p req) held
    x.request = (plan C law r R).working ∧
    HEq (x.family.test ()) (t.weaken (to_source C law r R)) ∧
    (x.evaluation ()).lift = ((L.supply.state p).evaluation ()).lift := by
  let z := initial C law r L R p req
  have eq : work C law r L z = (plan C law r R).working := by
    change (raised C law r R).overlay (L.supply.state p).request = _
    rw [req]
    rfl
  exact ⟨eq,PacketTest.weaken_heq req eq test
    (PacketRequest.overlay_refines_right (((mapping C r).refines _).trans z.property.1)) _,
    (mapping C r).evaluateOverlay_lift z.property.1 ((L.supply.state p).evaluation ())⟩

/-- All future demands are met on the chosen original paths.
For new real anchors use this same supply's independent tests
with exactly the old preparations.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:223–241,288–313`. -/
def supply : PacketPathSupply (core C r) (datum C law r) where
  History := paths C law r L
  state z := state C law r L z held
  free_rules z := L.supply.free_rules z.val.2
  next := nextPath C law r L
  requested z R ext words := PacketRequest.overlay_refines_left (polyDemand_refines R)
    (((mapping C r).refines _).trans (nextPath C law r L z R ext words).property.1)
  compatible z R ext words := LaterRequestExtension.overlay_step ext
    (L.supply.compatible z.val.2 _ (later C law r L z R ext) (nextPath_heldDemandsKept C law r L z R words))
    (polyDemand_refines R) (fun _ ht _ => ht)
  initial_joins := (datum C law r).availability.initial_joins
  extension_joins z R ext words := (nextPath C law r L z R ext words).property.2
  clock_expression z := L.supply.clock_expression z.val.2
  gap_expressions z := L.supply.gap_expressions z.val.2
  same_path z R ext words :=
    L.supply.same_path z.val.2 _ (later C law r L z R ext)
      (nextPath_heldDemandsKept C law r L z R words)
  anchor z R ext words :=
    L.supply.anchor z.val.2 _ (later C law r L z R ext)
      (nextPath_heldDemandsKept C law r L z R words)
  lifts z R ext words := by
    have liftEq (p : paths C law r L) :
        ((state C law r L p held).evaluation ()).lift = ((L.supply.state p.val.2).evaluation ()).lift :=
      (mapping C r).evaluateOverlay_lift p.property.1 ((L.supply.state p.val.2).evaluation ())
    exact (liftEq (nextPath C law r L z R ext words)).trans
      ((L.supply.lifts z.val.2 _ (later C law r L z R ext)
      (nextPath_heldDemandsKept C law r L z R words)).trans (liftEq z).symm)
  joins z R ext words s j hj := by
    have room (p : paths C law r L) :
        ((state C law r L p held).family.test ()).geometry.room s j =
          ((L.supply.state p.val.2).family.test ()).geometry.room s j :=
      ((L.supply.state p.val.2).family.test ()).weaken_room_of_backstep
        (PacketRequest.refines_refl _) rfl s j
    simp only [room]
    exact L.supply.joins z.val.2 _ (later C law r L z R ext) (nextPath_heldDemandsKept C law r L z R words) s j hj
  join_collars z R ext words s j hj := by
    have room (p : paths C law r L) :
        ((state C law r L p held).family.test ()).geometry.room s j =
          ((L.supply.state p.val.2).family.test ()).geometry.room s j :=
      ((L.supply.state p.val.2).family.test ()).weaken_room_of_backstep
        (PacketRequest.refines_refl _) rfl s j
    simp only [room]
    exact L.supply.join_collars z.val.2 _ (later C law r L z R ext)
      (nextPath_heldDemandsKept C law r L z R words) s j hj
  collar_window z R ext words :=
    (((polyOrdinaryEvaluationMap (polySourceTuple (inputs C) (maps C)) (.constant r)).controlsLoose
      R).collarWindowConstant).symm.le.trans
        (L.supply.collar_window z.val.2 _ (later C law r L z R ext) (nextPath_heldDemandsKept C law r L z R words))
  through_anchors R targets := by
    let P := restriction C r
    let M := mapping C r
    let S := raised C law r R
    let h := prepared C law r R
    obtain ⟨tests,history,realizes⟩ := L.supply.through_anchors (demand C law r R)
      (targets.ofRestrictionSmaller P (show (plan C law r R).working.ordinary.smaller ⊆
        (sourcePlan C law r R).working.ordinary.smaller from Set.Subset.rfl))
    refine ⟨IndependentAnchorTests.ofOverlayLooseMap (S := S) P M h tests M.coverage,
      fun a => initial C law r L R (history a) (realizes a).1,fun a => ?_⟩
    obtain ⟨eq,same,agree⟩ := initial_spec C law r L held R (history a) (realizes a).1
      (tests.family.test a) (realizes a).2.1
    exact ⟨eq,same,agree.trans ((realizes a).2.2.trans
      (M.evaluateOverlay_lift h (tests.evaluation a)).symm)⟩

theorem supply_growth :
    AvailabilityLabelGrowth (supply C law r L held) (datum C law r).uniform_forward_anchors.growthBound := by
  intro z X le
  change paths C law r L at z
  let old := L.supply.state z.val.2
  exact polynomialForward_labelGrowth (inputs C) (maps C) (.constant r) law.choose
    z.property.1 old.family old.evaluation (held.growth z.val.2) X le

#print axioms initial_spec
#print axioms supply
#print axioms supply_growth

end Hilbert16.CleanRoom.Calculation.Constant
