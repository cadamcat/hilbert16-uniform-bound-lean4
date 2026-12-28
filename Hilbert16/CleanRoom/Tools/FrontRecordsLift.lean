import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AlignedBlockMember
import Hilbert16.CleanRoom.Tools.AlignedBoundedLift
import Hilbert16.CleanRoom.Tools.BoundedExit
import Hilbert16.CleanRoom.Tools.ClosedBoundedRequest
import Hilbert16.CleanRoom.Tools.ClosedCopyAdmission
import Hilbert16.CleanRoom.Tools.ClosedCount
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.FrontBoundedLift
import Hilbert16.CleanRoom.Tools.FrontRecordsSlotCopy
import Hilbert16.CleanRoom.Tools.FrontSlotCopy
import Hilbert16.CleanRoom.Tools.PhysicalReplayGeometry
import Hilbert16.CleanRoom.Tools.PlacedClosedStart
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.QuietKeepsRoom
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.ScalingRegroupControl
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.ShiftedClosedStart
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomAlongWith
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.ZeroAfterAnchors
import Hilbert16.Retest.PrefixSupport
/-! # The bounded lift with all its records corrected in front

A lift on a closed start, whose every start stage
keeps its anchors moved by a vanishing amount on the inserted ordinary inputs
and on the free inputs which it adds, has a copy whose start is anchored at the
readings of its final anchors. The old chart stays the end of the structural
prefix; the start gets one selection and one correction in front, on all these
inputs, every later correction of the start leaves them, and every reading of
the lift holds on the copy along a selection of its hits.
Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:84–98,110–115,233–262,383–401,624–626,750–803`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

private theorem free_val_heqR {a c c' : ℕ} {f : Fin a ↪o Fin c} {f' : Fin a ↪o Fin c'}
    (h : HEq f' f) (hc : c' = c) (j : Fin a) : (f' j).val = (f j).val := by
  subst hc
  rw [eq_of_heq h]

/-- Two retentions from the same chart with equal free maps add the same free positions. -/
theorem Retention.freshFree_eq_of_heq {source : RootCertificate P A} {U V V' : Endpoint source}
    {g : Retention U V} {g' : Retention U V'} (hk : V'.k = V.k) (h : HEq g'.free g.free) :
    g'.freshFree = g.freshFree :=
  Set.ext fun v => by simp only [Retention.freshFree, Set.mem_setOf_eq, free_val_heqR h hk]

private theorem slot_val_heqR {a a' c c' : ℕ} (f : Fin a ↪o Fin c) (g : Fin a' ↪o Fin c')
    (ha : a' = a) (hc : c' = c) (hfg : HEq g f) (x : Fin a) (x' : Fin a') (hx : HEq x' x) :
    (g x').val = (f x).val := by
  subst ha hc
  obtain rfl := eq_of_heq hfg
  obtain rfl := eq_of_heq hx
  rfl

private theorem leadingSize_on_fieldsR {source : RootCertificate P A} {D : Endpoint source}
    {BD : PacketRegimeWitness D.field.core} {HD : StageHistory source D.slots BD} {τ : ℕ → ℕ}
    (points : BD.point = D.anchors.point ∘ τ)
    (q q' : Fin (D.d+1)) (e : q' = q) (nz : ¬ (D.slots q).core.tree.array.IsZero)
    (nz' : ¬ (HD.endpoint.slots q').core.tree.array.IsZero) (a : ℕ) :
    HD.endpoint.leadingSize q' nz' a = D.leadingSize q nz (τ a) := by
  subst e
  show HD.endpoint.field.monomial (HD.endpoint.firstExponent _ nz') (BD.point a) =
    D.field.monomial (D.firstExponent _ nz) (D.anchors.point (τ a))
  exact congrArg (HD.endpoint.field.monomial (HD.endpoint.firstExponent _ nz')) (congrFun points a)

namespace InductionCases

variable {origin : RootCertificate P A} {X : Endpoint origin.prepared}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 40000000 in
/-- The front copy of a bounded lift which moves all its records: the same old
chart, the start selected and corrected in front on its inserted ordinary inputs
and on its added free inputs, the changes replayed at the readings, and every
reading of the lift on the copy along a selection of its hits. The copy is
anchored at the readings of its final anchors. -/
theorem front_records_lift (calculus : Packages.FormulaPacketClosure origin.prepared)
    (fixed : ClosedResidualsFixed origin.prepared)
    {i : Fin (X.d+1)} {p : ℕ} {W' U' D : Endpoint origin.prepared} {C : Segment X X W'}
    (receipt : RegularPrefixReceipt C i p) (VV : Segment W' U' D) {r : ℕ} (M : Layout VV 0 r)
    (ok : M.Regular) (profile : PrefixData U') (ρ : ℕ → ℝ)
    (closedV : VV.retention.Closed VV.clock) (stored : VV.StoredStart)
    (reading : BoundedTaylorReading D (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots) p)
    (invariant : PrefixInvariant VV profile ρ (p-1))
    (bounds : M.Bounds (VV.hitScale ρ) (p-1) (profile.powers profile.shape.length) none)
    (positiveV : ∀ a, 0 < VV.hitScale ρ a) (decay : Tendsto (VV.hitScale ρ) atTop (𝓝 0))
    (roomV : VV.KeepsRoom ρ) (quietV : VV.retention.NoQuietStores)
    (room : U'.RoomForMoves (U'.n - W'.n) VV.retention.freshFree) :
    ∃ (U'' D' : Endpoint origin.prepared) (VV' : Segment W' U'' D') (M' : Layout VV' 0 r)
      (ok' : M'.Regular) (profile' : PrefixData U'') (ρ' : ℕ → ℝ) (τ : ℕ → ℕ),
      StrictMono τ ∧ U'.PlaceCopy (U'.n - W'.n) VV.retention.freshFree U'' ∧
      U''.instructions = [.select, .adjust] ++ U'.instructions ∧
      U''.StillAfter 2 (fun q : InputPlace => (∃ l < U''.n - W'.n, q = .ordinary l) ∨
        (∃ j ∈ VV'.retention.freshFree, q = .free j)) ∧
      D.SelectedFields D' τ ∧
      (∀ a, VV'.index a = VV.index (τ a)) ∧ (∀ a, VV'.hitScale ρ' a = VV.hitScale ρ (τ a)) ∧
      VV'.retention.Closed VV'.clock ∧ VV'.StoredStart ∧
      Nonempty (BoundedTaylorReading D' (VV'.outputSlot (C.outputSlot i receipt.hits.slots) ok'.1.slots) p) ∧
      PrefixInvariant VV' profile' ρ' (p-1) ∧
      M'.Bounds (VV'.hitScale ρ') (p-1) (profile'.powers profile'.shape.length) none ∧
      VV'.KeepsRoom ρ' ∧ VV'.retention.NoQuietStores ∧
      (∃ (c : ℝ) (pw : ℕ), 0 < c ∧
        VV'.retention.StartRoomAlongWith (U''.indexAt D' VV'.earlier) (VV'.hitScale ρ') c pw) ∧
      (VV'.outputSlot (C.outputSlot i receipt.hits.slots) ok'.1.slots).val =
        (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots).val ∧
      (∀ (nzD : ¬ (D.slots (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots)).core.tree.array.IsZero)
        (nzD' : ¬ (D'.slots (VV'.outputSlot (C.outputSlot i receipt.hits.slots) ok'.1.slots)).core.tree.array.IsZero)
        (a : ℕ), D'.leadingSize _ nzD' a = D.leadingSize _ nzD (τ a)) ∧
      VV'.ReferenceAligned ∧
      (W'.history.chain.cutsKeepSlices → D.history.chain.cutsKeepSlices → D'.history.chain.cutsKeepSlices) := by
  have unitsV : ∀ᶠ a in atTop, 0 < VV.hitScale ρ a ∧ VV.hitScale ρ a ≤ 1 := by
    filter_upwards [decay.eventually (ge_mem_nhds zero_lt_one)] with a ha
    exact ⟨positiveV a, ha⟩
  -- the lift with its scalings read as widths
  let Ws := VV.asThickness
  let Ms := M.asThickness
  have regS : Ms.Regular := M.asThickness_regular ok
  have validWs := VV.asThickness_valid ok.2.2.1
  have closedWs : Ws.retention.Closed Ws.clock := closedV
  have quietWs : Ws.retention.NoQuietStores := quietV
  have fixedWs : Ws.FreeResidualsFixed := fixed Ws closedWs quietWs validWs
  have names : W'.d = U'.d := closedV.count quietV
  -- the copy
  obtain ⟨U'', D', VV', τ, q, shift, instrU, zeroU, closed', _, changes', hfree, ⟨x, sx, start, sidx⟩, geo,
    stages, aligned, keepsSlices⟩ := Ws.front_records_slot_copy calculus regS.1 closedWs room
  have freshEq : VV'.retention.freshFree = VV.retention.freshFree :=
    Retention.freshFree_eq_of_heq start.k_eq hfree
  have nEq : U''.n = U'.n := start.n_eq
  have zeroU' : U''.StillAfter 2 (fun q : InputPlace => (∃ l < U''.n - W'.n, q = .ordinary l) ∨
      (∃ j ∈ VV'.retention.freshFree, q = .free j)) := by
    rw [freshEq, nEq]
    exact zeroU
  have receiptU := start
  obtain ⟨BU, HU, hU, _, _, _⟩ := receiptU
  subst hU
  have receiptD := q.final
  obtain ⟨BD, HD, hD, _, pointsD, _⟩ := receiptD
  subst hD
  have qcopy := q
  obtain ⟨physical, final, hτ, _, _, _, hd, _, index, _, map, _, position, node, free, slot⟩ := qcopy
  -- the hits, the layout and the admission of the copy
  have hits' := q.hits strictMono_id regS.1
  obtain ⟨M', _, _, _, hanchor, hsquare, hdomain, houtput, regOf⟩ := q.layout hits' Ms regS
  have noScale : ∀ jj dd ll (bb : Space ll) (uu : Space 1) (γ : Space U'.m)
      (st : 0 < exponentOfCoordinates U'.m γ) mm pos (vv : Option (PacketFormula dd (ll+1) U'.m U'.k)),
      VV'.changes[jj]? = some (.scaling dd bb uu γ st mm pos vv) →
      VV'.ReferenceAdmission jj (.scaling dd bb uu γ st mm pos vv) := by
    intro jj dd ll bb uu γ st mm pos vv hc
    have e : VV'.changes = Ws.changes := eq_of_heq changes'
    rw [e] at hc
    exact False.elim (VV.asThickness_noScaling jj _ hc)
  have validS' : ∀ jj c, VV'.changes[jj]? = some c → VV'.validChange jj c :=
    Segment.valid_on_copied_references fixedWs validWs calculus physical start changes' node free position
      stages noScale
  have regM : M'.Regular := regOf validS'
  -- the scale of the copy
  let ρ' : ℕ → ℝ := ρ ∘ sx
  have width : ∀ a, VV'.hitScale ρ' a = VV.hitScale ρ (τ a) := by
    intro a
    show ρ (sx (HU.endpoint.indexAt HD.endpoint VV'.earlier a)) = ρ (U'.indexAt D VV.earlier (τ a))
    exact congrArg ρ (congrFun sidx a)
  have units' : ∀ᶠ a in atTop, 0 < VV'.hitScale ρ' a ∧ VV'.hitScale ρ' a ≤ 1 := by
    filter_upwards [hτ.tendsto_atTop.eventually unitsV] with a ha
    rw [width]
    exact ha
  have namesU : HEq (Factors.named HU.endpoint.m HU.endpoint.instructions) (Factors.named U'.m U'.instructions) := by
    rw [instrU, Factors.named_front_select_adjust]
    exact HEq.rfl
  -- the prefix conditioning of the copy
  have invS : PrefixInvariant Ws (profile.asThickness VV) ρ (p-1) := invariant.asThickness unitsV
  have lengthP : (profile.asThickness VV).shape.length = profile.shape.length := by
    change VV.asThickness.shape.length = profile.shape.length
    rw [← invariant.1.1]
    exact Change.asThickness_shape_length _
  have boundsS : Ms.Bounds (Ws.hitScale ρ) (p-1)
      ((profile.asThickness VV).powers (profile.asThickness VV).shape.length) none := by
    rw [lengthP]
    change M.Bounds (VV.hitScale ρ) (p-1) (profile.powers profile.shape.length) none
    exact bounds
  obtain ⟨profile', inv', bounds'⟩ := geo.prefix_replay calculus invS boundsS regM physical start final hτ
    changes' position free map namesU index (funext width) units' hanchor hsquare hdomain houtput
  -- the stored start, the room and the start room
  have changesEq : VV'.changes = Ws.changes := eq_of_heq changes'
  have stored' : VV'.StoredStart := Segment.StoredStart.on_copy geo start changesEq stored.asThickness
  have keeps' : VV'.KeepsRoom ρ' := q.keepsRoom width (VV.asThickness_keepsRoom roomV)
  have alignedV : VV'.ReferenceAligned := Eventually.of_forall aligned
  obtain ⟨cS, pwS, hcS, roomS⟩ := VV'.aligned_startRoomAlong alignedV keeps' tendsto_id (K := 1)
    (σ := VV'.hitScale ρ') (by
      filter_upwards [units'] with a ha
      exact ⟨ha.1.le, ha.2, le_of_eq (pow_one _)⟩)
  -- the output slot of the copy
  have hslot : VV'.outputSlot (C.outputSlot i receipt.hits.slots) regM.1.slots =
      VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots := by
    apply Fin.ext
    exact slot_val_heqR Ws.retention.slot VV'.retention.slot rfl (congrArg (· + 1) hd) slot
      (C.outputSlot i receipt.hits.slots) (C.outputSlot i receipt.hits.slots) HEq.rfl
  have reading' : BoundedTaylorReading HD.endpoint (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots) p :=
    ⟨reading.nonzero, reading.value, reading.analytic, reading.coefficient, reading.direction, reading.top,
      reading.top_nonzero, reading.gamma, reading.survives, reading.argument, reading.derivatives⟩
  have hidx : ∀ a, VV'.index a = VV.index (τ a) := fun a => congrFun index a
  refine ⟨HU.endpoint, HD.endpoint, VV', M', regM, profile', ρ', τ, hτ, shift, instrU, zeroU', final, hidx, width,
    closed', stored', ⟨hslot ▸ reading'⟩, inv', bounds', keeps', Retention.noQuietStores_of_count _ names,
    ⟨cS, pwS, hcS, roomS⟩, congrArg Fin.val hslot, fun nzD nzD' a => ?_, alignedV, keepsSlices⟩
  exact leadingSize_on_fieldsR pointsD _ _ hslot nzD nzD' a

#print axioms Retention.freshFree_eq_of_heq
#print axioms front_records_lift

end InductionCases

end Hilbert16.CleanRoom
