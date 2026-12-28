import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ExponentialDatum
import Hilbert16.CleanRoom.ExponentialPaths
import Hilbert16.CleanRoom.ExponentialRooms
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorLabelGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Continuation of the current monomial along the chosen source path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Exponential

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.ExponentialMonomial Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (source : SourceDatum C) (γ : Space m)
  {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (source.data.plan Q).working ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}
  {items : List (PacketAtom C)} {points : ι → ℂ} {cost : ComplexPathLiftControl}
  (L : ComplexPacketLiftFamily (D := source.data) (R := Q) A E items points cost)
  (held : LiftedPrefix L)

/-- Lift an initial state of the returned continuation at its
prepared working request. Source: `04-calculus.tex:223–241,288–354`. -/
def initial (R : PacketRequest m n k b) (p : L.supply.History)
    (req : (L.supply.state p).request = (sourcePlan C source γ R).working) :
    paths C source γ L := by
  refine ⟨(R,p),?_,?_⟩
  · exact req.symm ▸ paid C source γ R
  · change displayedSideNeed F C γ (coeff C) R _ ≤ (L.supply.state p).request.minimumSideWeight
    rw [req]
    exact (displayedSideNeed_le_base F C γ (coeff C) (rep C) source.data R).trans
      (sourcePlan C source γ R).refines.2.2.2.2.1

theorem initial_spec (R : PacketRequest m n k b) (p : L.supply.History)
    (req : (L.supply.state p).request = (sourcePlan C source γ R).working)
    (t : PacketTest F n b (sourcePlan C source γ R).working)
    (test : HEq ((L.supply.state p).family.test ()) t) :
    let x := state C source γ L (initial C source γ L R p req) held
    x.request = (plan C source γ R).working ∧
    HEq (x.family.test ()) (t.weaken
      (displayedPlan_refines_base F C γ (coeff C) (rep C) source.data R)) ∧
    (x.evaluation ()).lift = ((L.supply.state p).evaluation ()).lift := by
  let z := initial C source γ L R p req
  have eq : work C source γ L z = (plan C source γ R).working := by
    change displayedMergeRequest F C γ (coeff C) (rep C) R (L.supply.state p).request = _
    rw [req]
    rfl
  exact ⟨eq,packetTest_weaken_heq req eq test
    (displayedMergeRequest_refines_right F C γ (coeff C) (rep C) R _ z.property.1) _,rfl⟩

theorem compatible (z : paths C source γ L) (R : PacketRequest m n k b)
    (ext : LaterRequestExtension (work C source γ L z) R)
    (words : HeldDemandsKept (work C source γ L z) R) :
    LaterRequestExtension (work C source γ L z) (work C source γ L (nextPath C source γ L z R ext words)) := by
  have step :=
    L.supply.compatible z.val.2 _ (later C source γ L z R ext)
      (nextPath_heldDemandsKept C source γ L z R words)
  have original := displayedSourceRequest_refines F C γ (coeff C) (rep C) R
  obtain ⟨⟨_,joins,_,_,side,eps,_,normal,jet,taylor,buffer,small,large,ordinary⟩,
    precision,powers,safe,collar,same,_⟩ := step
  exact ⟨⟨ext.1.1.trans (Finset.subset_union_left.trans Finset.subset_union_left),joins,ext.1.2.2.1.trans original.2.2.1,
      fun u hu => original.2.2.2.1 _ (ext.1.2.2.2.1 u hu),side,eps,
      ext.1.2.2.2.2.2.2.1,normal,jet,taylor,buffer,small,large,ordinary⟩,
    precision,powers,safe,collar,same,ext.2.2.2.2.2.2⟩

/-- All future requests can use this same source continuation.
For real anchors, take the base targets of the exponential and
use the original independent tests at those targets.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:223–241,288–354`. -/
def supply : PacketPathSupply (currentCore C γ) (datumOn C γ source.data) where
  History := paths C source γ L
  state z := state C source γ L z held
  free_rules z := L.supply.free_rules z.val.2
  next := nextPath C source γ L
  requested z R ext words := displayedMergeRequest_refines_left F C γ (coeff C) (rep C)
    R _ (nextPath C source γ L z R ext words).property.1
  compatible := compatible C source γ L
  initial_joins := (datumOn C γ source.data).availability.initial_joins
  extension_joins z R ext words :=
    L.supply.extension_joins z.val.2 _ (later C source γ L z R ext)
      (nextPath_heldDemandsKept C source γ L z R words)
  clock_expression z := L.supply.clock_expression z.val.2
  gap_expressions z := L.supply.gap_expressions z.val.2
  same_path z R ext words :=
    L.supply.same_path z.val.2 _ (later C source γ L z R ext)
      (nextPath_heldDemandsKept C source γ L z R words)
  anchor z R ext words :=
    L.supply.anchor z.val.2 _ (later C source γ L z R ext)
      (nextPath_heldDemandsKept C source γ L z R words)
  lifts z R ext words :=
    L.supply.lifts z.val.2 _ (later C source γ L z R ext)
      (nextPath_heldDemandsKept C source γ L z R words)
  joins z R ext words s j hj := by
    have room (p : paths C source γ L) :
        ((state C source γ L p held).family.test ()).geometry.room s j =
          ((L.supply.state p.val.2).family.test ()).geometry.room s j :=
      ((L.supply.state p.val.2).family.test ()).weaken_room_of_backstep
        (PacketRequest.refines_refl _) rfl s j
    simp only [room]
    exact L.supply.joins z.val.2 _ (later C source γ L z R ext)
      (nextPath_heldDemandsKept C source γ L z R words) s j hj
  join_collars z R ext words s j hj := by
    have room (p : paths C source γ L) :
        ((state C source γ L p held).family.test ()).geometry.room s j =
          ((L.supply.state p.val.2).family.test ()).geometry.room s j :=
      ((L.supply.state p.val.2).family.test ()).weaken_room_of_backstep
        (PacketRequest.refines_refl _) rfl s j
    simp only [room]
    exact L.supply.join_collars z.val.2 _ (later C source γ L z R ext)
      (nextPath_heldDemandsKept C source γ L z R words) s j hj
  collar_window z R ext words :=
    L.supply.collar_window z.val.2 _ (later C source γ L z R ext)
      (nextPath_heldDemandsKept C source γ L z R words)
  through_anchors R targets := by
    obtain ⟨tests,history,realizes⟩ := L.supply.through_anchors (demandOn C γ source.data R)
      (displayedBaseTargets F C source.data γ (coeff C) (rep C) R targets)
    refine ⟨displayedIndependentAnchorTestsOfBase F C source.data γ (coeff C) (rep C) R targets tests,
      fun a => initial C source γ L R (history a) (realizes a).1,fun a => ?_⟩
    obtain ⟨eq,same,agree⟩ := initial_spec C source γ L held R (history a) (realizes a).1
      (tests.family.test a) (realizes a).2.1
    exact ⟨eq,same,agree.trans (realizes a).2.2⟩

theorem supply_growth :
    AvailabilityLabelGrowth (supply C source γ L held) (datumOn C γ source.data).uniform_forward_anchors.growthBound := by
  intro z X le
  change paths C source γ L at z
  let old := L.supply.state z.val.2
  exact displayedLabelGrowth_ofFactorDemand F C γ (coeff C) (rep C) z.property.1 Unit
    old.family old.evaluation _ X le.1
    (held.growth z.val.2 _ (factor_refines C γ z.property.1 le))

#print axioms initial_spec
#print axioms supply
#print axioms supply_growth

end Hilbert16.CleanRoom.Calculation.Exponential
