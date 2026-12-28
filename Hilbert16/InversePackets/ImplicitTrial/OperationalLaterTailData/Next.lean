import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.HeldPreparationLists
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LaterWordJoinLoose
import Hilbert16.Blueprint.Pending.LaterWordJoinRefinesRight
import Hilbert16.Blueprint.Pending.OverlayLaterStep
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Carrier
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.HeldSource
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.History
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Plan
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Requests
import Hilbert16.OwningSymbols.Pending.PreparedNextHeld
import Hilbert16.OwningSymbols.Pending.TailKeepsHeldDemands
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
/-! # Continuing selected histories with newly prepared finite demands -/

noncomputable section

namespace Hilbert16.InversePackets.OperationalLaterTailData

open Hilbert16.Blueprint Hilbert16.OwningSymbols Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {g : Bool → LiftedFunction Tag (n + k)}
  {T : PacketTailCore C D p 0 g}

namespace History

def nextPreparation (_h : History T) (R' : PacketRequest m n k b) :
    FinitePreparation (C := C) p T.atlas R' := finitePreparation p T.atlas R'

def nextRequest (h : History T) (R' : PacketRequest m n k b) : PacketRequest m n k b :=
  (laterWordRequestJoin (D.availability.state h.base).request
    (sourceRequest T (h.nextPreparation R'))).raiseSideWeight
      (sidePayment T (h.nextPreparation R'))

/-- The native path already has the words needed by the later demand
while its join remains fixed. -/
theorem next_wordsKept (h : History T) (reads : TailDemandReadsWords T)
    {R' : PacketRequest m n k b} (words : WordsKept h.working R') :
    WordsKept (D.availability.state h.base).request (h.nextRequest R') := by
  intro held
  let new := h.nextPreparation R'
  have sub : (tailRequest T new).derivatives ⊆ (tailRequest T h.preparation).derivatives := by
    rw [(tail_controls T new).derivatives, (tail_controls T h.preparation).derivatives,
      ← h.preparation.controls.derivatives]
    exact words held
  have paid : (demand T h.preparation).derivatives ⊆ (D.availability.state h.base).request.derivatives :=
    h.refines.2.2.1
  exact Finset.union_subset Finset.Subset.rfl
    ((reads (R := tailRequest T new) (Q := tailRequest T h.preparation)
      (laterPart_prefix p new.plan.working) (laterPart_prefix p h.preparation.plan.working) sub).trans paid)

/-- The native request of a selected history pays the held demands of its next
native request.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,291–313. -/
theorem next_held (laws : T.KeepsHeldDemands) (reads : TailDemandReadsWords T) (h : History T)
    {R' : PacketRequest m n k b} (kept : HeldDemandsKept h.working R') :
    HeldDemandsKept (D.availability.state h.base).request (h.nextRequest R') := by
  let N := (D.availability.state h.base).request
  have zeros : ListsFixedZeros C h.working := finitePreparation_zeros p T.atlas h.input
  have finite : HeldDemandsKept h.working (h.nextPreparation R').plan.working :=
    finitePreparation_overlay_held p T.atlas kept
  have shape := T.demand_sameShape (tailInput p h.working) (tailInput p h.preparation.plan.working)
    (laterPart_prefix p h.working) (laterPart_prefix p h.preparation.plan.working) ⟨rfl, rfl, rfl, rfl⟩
  have tail : ListsItems (T.demand (tailInput p h.working) (laterPart_prefix p h.working)) N :=
    shape.listsItems.trans ((demand_growth_raised T h.preparation).refines.trans h.refines).listsItems
  have source : HeldPreparationItems N (sourceRequest T (h.nextPreparation R')) :=
    sourceRequest_heldPreparation laws (h.nextPreparation R') zeros finite
      h.working_refines.listsItems tail Finset.Subset.rfl rfl
  have next := (source.joinNext Finset.Subset.rfl (fun _ mem => mem) (fun _ mem => mem)
    Finset.Subset.rfl rfl).raiseSideWeight (sidePayment T (h.nextPreparation R'))
  exact ⟨h.next_wordsKept reads kept.words, next.1, next.2⟩

/-- The later-tail demand filters transitions by their own
prefix, then applies the tail preparation. Restoring the unfiltered
input does not create a transition at a previously chosen join.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem source_transitions (h : History T) (R' : PacketRequest m n k b) :
    TransitionOrigins R'.transitions h.preparation.plan.working.transitions
      (sourceRequest T (h.nextPreparation R')).transitions
      (sourceRequest T h.preparation).transitions := by
  classical
  let X := h.nextPreparation R'
  let Y := h.preparation
  have sel : TransitionOrigins R'.transitions Y.plan.working.transitions
      (tailRequest T X).transitions (tailRequest T Y).transitions :=
    TransitionOrigins.filter (fun t =>
      decide (IsLaterTailLabel p.castSucc ⟨t.band.castSucc, t.prefixValues⟩))
  exact (TransitionOrigins.identity R'.transitions Y.plan.working.transitions).append
    (sel.trans (T.demand_transitions (tailRequest T X) (tailRequest T Y)
      (laterPart_prefix p X.plan.working)
      (laterPart_prefix p Y.plan.working)))

theorem next_base_extension (h : History T) (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.working R') :
    LaterRequestExtension (D.availability.state h.base).request (h.nextRequest R') := by
  have h0 := LaterRequestExtension.of_controlsLoose
    (PacketRequest.overlay_controls h.preparation.plan.working (D.availability.state h.base).request)
    (source_controls T (h.nextPreparation R')) hr
    ((h.source_transitions R').keeps (P := h.working) (P' := R')
      hr.2.2.2.2.2.2 Finset.Subset.rfl h.refines.2.2.2.2.2.2.1)
  exact ⟨h0.1.trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines, h0.2⟩

theorem raised_refines_next (h : History T) (R' : PacketRequest m n k b) :
    (raisedRequest T (h.nextPreparation R')).Refines (h.nextRequest R') :=
  refines_raise (laterWordRequestJoin_refines_right _ _) _

theorem growth_extension_next (h : History T) (R' : PacketRequest m n k b) :
    (demand T (h.nextPreparation R')).GrowthExtension (h.nextRequest R') :=
  (demand_growth_source T (h.nextPreparation R')).trans
    (PacketRequest.GrowthExtension.trans
      ⟨laterWordRequestJoin_refines_right _ _, rfl, Finset.subset_union_right,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (PacketRequest.growthExtension_raiseSideWeight _ _))

def next (h : History T) (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.working R') (laws : T.KeepsHeldDemands)
    (reads : TailDemandReadsWords T) (kept : HeldDemandsKept h.working R') : History T :=
  let ext := h.next_base_extension R' hr
  let nativeHeld := next_held laws reads h kept
  { input := R'
    base := D.availability.next h.base (h.nextRequest R') ext nativeHeld
    refines := (h.raised_refines_next R').trans (D.availability.requested h.base _ ext nativeHeld)
    growth := D.uniform_forward_anchors.next_growth h.base _ ext nativeHeld _ (h.growth_extension_next R') }

theorem next_requested (h : History T) (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.working R') (laws : T.KeepsHeldDemands)
    (reads : TailDemandReadsWords T) (kept : HeldDemandsKept h.working R') : R'.Refines (h.next R' hr laws reads kept).working :=
  PacketRequest.overlay_refines_left (h.nextPreparation R').plan.refines (h.next R' hr laws reads kept).lower_refines

theorem next_compatible (h : History T) (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.working R') (laws : T.KeepsHeldDemands)
    (reads : TailDemandReadsWords T) (kept : HeldDemandsKept h.working R') :
    LaterRequestExtension h.working (h.next R' hr laws reads kept).working :=
  LaterRequestExtension.overlay_step hr
    (D.availability.compatible h.base _ (h.next_base_extension R' hr) (next_held laws reads h kept))
    (h.nextPreparation R').plan.refines (fun _ ht _ => ht)

theorem next_joins (h : History T) (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.working R') (laws : T.KeepsHeldDemands)
    (reads : TailDemandReadsWords T) (kept : HeldDemandsKept h.working R') :
    (h.next R' hr laws reads kept).working.retainedJoins = R'.retainedJoins :=
  (D.availability.extension_joins h.base _ (h.next_base_extension R' hr) (next_held laws reads h kept)).trans
    (source_controls T (h.nextPreparation R')).retainedJoins

theorem next_collar_window (h : History T) (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.working R') (laws : T.KeepsHeldDemands)
    (reads : TailDemandReadsWords T) (kept : HeldDemandsKept h.working R') :
    R'.collarWindowConstant ≤ (h.next R' hr laws reads kept).working.collarWindowConstant := by
  have hcol := D.availability.collar_window h.base _ (h.next_base_extension R' hr) (next_held laws reads h kept)
  change (sourceRequest T (h.nextPreparation R')).collarWindowConstant ≤ _ at hcol
  rw [(source_controls T (h.nextPreparation R')).collarWindowConstant] at hcol
  exact hcol

end History

end Hilbert16.InversePackets.OperationalLaterTailData
