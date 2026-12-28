import Hilbert16.Blueprint.FlagCalculus.HeldPreparationLists
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Carrier
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.HeldSource
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.History
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Requests
import Hilbert16.OwningSymbols.Pending.TailKeepsHeldDemands
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
/-! # Plans with a fixed output carrier and the actual source room -/

noncomputable section

namespace Hilbert16.InversePackets.OperationalLaterTailData

open Hilbert16.Blueprint Hilbert16.OwningSymbols Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {g : Bool → LiftedFunction Tag (n + k)}
  (T : PacketTailCore C D p 0 g)
  {R : PacketRequest m n k b} (P : FinitePreparation (C := C) p T.atlas R)

def sourcePlan : PlannedPacketRequest C R := by
  let Q := D.plan (raisedRequest T P)
  have hPQ := (plan_refines_raised T P).trans Q.refines
  exact {
    working := P.plan.working.overlay Q.working
    refines := PacketRequest.overlay_refines_left P.plan.refines hPQ
    comparisons := Q.comparisons
    comparisons_clockFree := Q.comparisons_clockFree
    buffer_requests := fun q hq => Q.buffer_requests q
      ((source_controls T P).angularBufferPowers.symm ▸ hq)
    safe_interval := Q.safe_interval.trans (source_controls T P).safeIntervalLength.le
    collar_window := (source_controls T P).collarWindowConstant.symm.le.trans Q.collar_window
    truncation := P.plan.truncation
    truncation_terms := P.plan.truncation_terms
    child_use := P.plan.child_use
    backgroundTruncation := P.plan.backgroundTruncation
    backgroundTruncation_terms := P.plan.backgroundTruncation_terms
    background_child_use := P.plan.background_child_use }

theorem sourcePlan_joins : (sourcePlan T P).working.retainedJoins = R.retainedJoins :=
  (D.availability.initial_joins (raisedRequest T P)).trans (source_controls T P).retainedJoins

def tailPlan (R : PacketRequest m n k b) : PlannedPacketRequest C R :=
  sourcePlan T (finitePreparation p T.atlas R)

/-- The operational plan pays the held items and entering prefixes of a later
plan. Its lists are those of the finite preparation, and its normalizations are
chosen by the native plan at the two raised source requests.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,291–313. -/
theorem tailPlan_keepsHeld (laws : T.KeepsHeldDemands) (reads : TailDemandReadsWords T)
    (planHeld : PlanKeepsHeld D) : PreparationKeepsHeld C (fun R => (tailPlan T R).working) := by
  intro L R _ kept
  let P := finitePreparation (C := C) p T.atlas L
  let Q := finitePreparation (C := C) p T.atlas R
  have finite : HeldDemandsKept P.plan.working Q.plan.working := finitePreparation_heldDemandsKept p T.atlas kept
  have raised := raisedRequest_heldDemandsKept laws reads P Q (finitePreparation_zeros p T.atlas L) finite
  have native := planHeld ((finitePreparation_zeros p T.atlas L).mono (plan_refines_raised T P)) raised
  have joins : (tailPlan T L).working.retainedJoins = P.plan.working.retainedJoins :=
    (sourcePlan_joins T P).trans P.controls.retainedJoins.symm
  have nativeJoins : (tailPlan T L).working.retainedJoins =
      (D.plan (raisedRequest T P)).working.retainedJoins := rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j joined x listed near
    exact finite.items.labels j (joins ▸ joined) x listed near
  · intro j joined u listed near
    exact finite.items.uses j (joins ▸ joined) u listed near
  · intro j joined r listed
    exact native.1.normalizations j (nativeJoins ▸ joined) r listed
  · intro j joined t listed near fresh
    exact finite.items.transitions j (joins ▸ joined) t listed near fresh
  · intro j joined t listed near
    exact finite.items.earlierTransitions j (joins ▸ joined) t listed near
  · intro j joined
    exact finite.entries j (joins ▸ joined)

#print axioms tailPlan_keepsHeld

end Hilbert16.InversePackets.OperationalLaterTailData
