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
import Hilbert16.CleanRoom.BoundarySegment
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
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixBuild
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedBlockMember
import Hilbert16.CleanRoom.Tools.BoundedExit
import Hilbert16.CleanRoom.Tools.ClosedBoundedLift
import Hilbert16.CleanRoom.Tools.ClosedBoundedRequest
import Hilbert16.CleanRoom.Tools.ClosedCopyAdmission
import Hilbert16.CleanRoom.Tools.ClosedCount
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.EndSlotCopy
import Hilbert16.CleanRoom.Tools.ExactResponse
import Hilbert16.CleanRoom.Tools.FrontNormalization
import Hilbert16.CleanRoom.Tools.PhysicalCompletedControl
import Hilbert16.CleanRoom.Tools.PhysicalIndependentControl
import Hilbert16.CleanRoom.Tools.PhysicalPairedProfileData
import Hilbert16.CleanRoom.Tools.PhysicalReplayGeometry
import Hilbert16.CleanRoom.Tools.PhysicalSelectedBounds
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.QuietKeepsRoom
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.ScalingRegroupControl
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomAlongWith
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.Retest.PrefixSupport
/-! # The bounded-center lift with its start anchored at its hits

The lift of a visible center at bounded transverse ratio is read again on a copy
whose start is anchored at the readings of its final anchors: the old chart of
the lift is selected along the hits with a zero correction, the start of the
lift is selected and corrected to the readings, and the changes of the lift,
with its scalings read as their widths, are replayed there. The stored start,
the whole prefix conditioning, the room, the Taylor reading at the end, the
leading size and the start room are read on the copy along a selection of the
old hits, and the start of the copy is anchored at its hits.
Source: `05-elimination.tex:233–262,383–401,750–803`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

section Stores

variable {source : RootCertificate P A}

/-- A store is read again from a start with the same fields at a stage with the
same fields, through the same map. -/
theorem Endpoint.Earlier.Stores.on_fields {I W W' : Endpoint source}
    {BI : PacketRegimeWitness I.field.core} {HI : StageHistory source I.slots BI}
    {h : I.Earlier W} {h' : HI.endpoint.Earlier W'}
    {y : ℕ → Space (W.n + W.k)} {u : ℕ → ℕ} (fields : W.FieldsAt W' y u)
    (map : HEq (HI.endpoint.inputAt W' h') (I.inputAt W h))
    {f : PacketFormula (I.d+1) I.n I.m I.k} (stored : h.Stores f) : h'.Stores f := by
  obtain ⟨B', H', rfl, _, _, _⟩ := fields
  obtain ⟨j, hj⟩ := stored
  refine ⟨j, fun x hx => ?_⟩
  rw [eq_of_heq map]
  exact hj x hx

/-- The stored start is read again on a replay with the same changes whose start
has the same fields. -/
theorem Segment.StoredStart.on_copy {Z I E Z' E' : Endpoint source}
    {BI : PacketRegimeWitness I.field.core} {HI : StageHistory source I.slots BI}
    {S : Segment Z I E} {S' : Segment Z' HI.endpoint E'} (geo : S.ReplayGeometry S')
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ} (ref : I.FieldsAt HI.endpoint x s)
    (changes : S'.changes = S.changes) (stored : S.StoredStart) : S'.StoredStart := by
  obtain ⟨st, hst, hidx, hstore, hlit⟩ := stored
  obtain ⟨y, u, receipt, old, new, _, _, prefixMap, _⟩ := geo.at_boundary ref (heq_of_eq changes) st
  refine ⟨st, by rw [changes]; exact hst, ?_, fun j => ?_, fun j => ?_⟩
  · show ((S'.changes.take st).filterMap Change.shape).length = 0
    rw [changes]
    exact hidx
  · exact Endpoint.Earlier.Stores.on_fields receipt prefixMap (hstore j)
  · obtain ⟨i, hi, d, l, z, hz, hc⟩ := hlit j
    exact ⟨i, hi, d, l, z, hz, by rw [changes]; exact hc⟩

/-- The scalings read as their widths keep the stored start. -/
theorem Segment.StoredStart.asThickness {Z I E : Endpoint source} {S : Segment Z I E}
    (stored : S.StoredStart) : S.asThickness.StoredStart := by
  obtain ⟨st, hst, hidx, hstore, hlit⟩ := stored
  have list : S.asThickness.changes = S.changes.map Change.asThickness := rfl
  refine ⟨st, by rw [list, List.length_map]; exact hst, by rw [S.asThickness_structuralIndex]; exact hidx,
    fun j => ?_, fun j => ?_⟩
  · have key : ∀ (W : Endpoint source), W = S.stage st → ∀ h' : I.Earlier W, h'.Stores (.ordinary j) := by
      intro W hW h'
      subst hW
      exact hstore j
    exact key _ (S.asThickness_stage st) _
  · obtain ⟨i, hi, d, l, z, hz, hc⟩ := hlit j
    refine ⟨i, hi, d, l, z, hz, ?_⟩
    rw [list, List.getElem?_map, hc]
    all_goals rfl

end Stores

namespace Segment

variable {source : RootCertificate P A} {e r : ℕ}
  {X X' I I' E E' : Endpoint source} {B : Segment X I E} {C : Segment X' I' E'}
  {ρ ρ' : ℕ → ℝ} {t : ℕ → ℕ} {order : ℕ} {D : PrefixData I}
  {L : Layout B e r} {M : Layout C e r}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- The selected exact replay preserves the prefix conditioning and its bounds,
without the order of the records. -/
theorem ReplayGeometry.prefix_replay (geo : B.ReplayGeometry C)
    (calculus : Packages.FormulaPacketClosure source)
    (profile : PrefixInvariant B D ρ order)
    (bounds : L.Bounds (B.hitScale ρ) order (D.powers D.shape.length) none) (regular : M.Regular)
    {u : ℕ → ℕ} (physical : X.SelectedFields X' u)
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ} (initial : I.FieldsAt I' x s)
    (sel : E.SelectedFields E' t) (ht : StrictMono t)
    (changes : HEq C.changes B.changes) (position : HEq C.retention.position B.retention.position)
    (free : HEq C.retention.free B.retention.free) (map : HEq C.atStart B.atStart)
    (names : HEq (Factors.named I'.m I'.instructions) (Factors.named I.m I.instructions))
    (clock : u ∘ C.index = B.index ∘ t) (width : C.hitScale ρ' = B.hitScale ρ ∘ t)
    (unit : ∀ᶠ a in atTop, 0 < C.hitScale ρ' a ∧ C.hitScale ρ' a ≤ 1)
    (anchor : HEq M.anchor (L.anchor ∘ t)) (square : HEq M.square (L.square ∘ t))
    (domain : HEq M.domain (L.domain ∘ t)) (output : HEq M.output (L.output ∘ t)) :
    ∃ D' : PrefixData I', PrefixInvariant C D' ρ' order ∧
      M.Bounds (C.hitScale ρ') order (D'.powers D'.shape.length) none := by
  obtain ⟨D',agrees,generators,powers,_,_,_,records,extra,shape⟩ :=
    paired_profile_data calculus D profile.1 initial changes names
  have generatorRoom := generatorRoom_on_paired_fields profile.2.2.1 physical initial sel ht free map generators
    (congrFun powers 0) width
  have test : B.GeneratorsAt E ρ D := by
    simpa only [B.stage_last] using (profile.2.2.2.1 B.changes.length le_rfl).2
  have station : E.FieldsAt E' (E.anchors.point ∘ t) t := sel
  have suffixMap : HEq (E'.inputAt E' (Or.inl rfl)) (E.inputAt E (Or.inl rfl)) := by
    obtain ⟨W,H,rfl,_,_,_⟩ := sel
    rw [Endpoint.inputAt_refl,Endpoint.inputAt_refl]
  have tested := GeneratorsAt.on_paired_fields test initial sel ht station (Or.inl rfl) (Or.inl rfl) suffixMap
    generators width
  have length : C.changes.length = B.changes.length := by
    obtain ⟨W,H,rfl,_,_,_⟩ := initial
    rw [eq_of_heq changes]
  have done (j : ℕ) (hj : j ≤ C.changes.length) : C.Completed j ρ' order D' := by
    obtain ⟨y,v,receipt,p,p',h,h',prefixMap,suffixMap⟩ := geo.at_boundary initial changes j
    exact (profile.2.2.2.1 j (length ▸ hj)).1.on_paired_fields calculus physical initial sel ht receipt changes
      position free p p' prefixMap h h' suffixMap powers records extra clock width
  have newProfile : PrefixInvariant C D' ρ' order :=
    PrefixInvariant.of_completed unit agrees regular.2.1 generatorRoom tested done
  refine ⟨D', newProfile, ?_⟩
  rw [powers,shape,width]
  exact L.bounds_on_selected_maps physical t ht anchor square domain output bounds

#print axioms ReplayGeometry.prefix_replay

end Segment

namespace InductionCases

variable {origin : RootCertificate P A} {X Z I E : Endpoint origin.prepared}

private theorem slot_val_heq {a a' c c' : ℕ} (f : Fin a ↪o Fin c) (g : Fin a' ↪o Fin c')
    (ha : a' = a) (hc : c' = c) (hfg : HEq g f) (x : Fin a) (x' : Fin a') (hx : HEq x' x) :
    (g x').val = (f x).val := by
  subst ha hc
  obtain rfl := eq_of_heq hfg
  obtain rfl := eq_of_heq hx
  rfl

private theorem leadingSize_on_fields {source : RootCertificate P A} {D : Endpoint source}
    {BD : PacketRegimeWitness D.field.core} {HD : StageHistory source D.slots BD} {τ : ℕ → ℕ} (points : BD.point = D.anchors.point ∘ τ)
    (q q' : Fin (D.d+1)) (e : q' = q) (nz : ¬ (D.slots q).core.tree.array.IsZero)
    (nz' : ¬ (HD.endpoint.slots q').core.tree.array.IsZero) (a : ℕ) :
    HD.endpoint.leadingSize q' nz' a = D.leadingSize q nz (τ a) := by
  subst e
  show HD.endpoint.field.monomial (HD.endpoint.firstExponent _ nz') (BD.point a) =
    D.field.monomial (D.firstExponent _ nz) (D.anchors.point (τ a))
  exact congrArg (HD.endpoint.field.monomial (HD.endpoint.firstExponent _ nz')) (congrFun points a)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 40000000 in
/-- The lift of a visible center at bounded transverse ratio on a closed start,
with its start anchored at its hits: the old chart of the lift is the selection
of the end of the structural prefix along the hits with a zero correction, and
every reading of the lift holds on this copy, with the hits of the original
chart read through that selection. -/
theorem projected.closed_bounded_lift_aligned {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (high : 1 < p) (order : leadingOrder X i p)
    (S : Segment Z I E) {r₀ : ℕ} {L : Layout S 0 r₀} (resp : S.VisibleResponse j L)
    (positive : ∀ᶠ a in atTop, Z.samples j a ≠ 0)
    (nz : ¬ (E.slots (S.outputSlot j resp.regular.1.slots)).core.tree.array.IsZero)
    (K₀ : ℝ) (hK₀ : 0 < K₀)
    (often : ∃ᶠ a in atTop, |w (S.index a)| ≤ K₀ * centerScale E (S.outputSlot j resp.regular.1.slots) nz l a)
    (calculus : Packages.FormulaPacketClosure origin.prepared) (fixed : ClosedResidualsFixed origin.prepared) :
    ∃ (W' : Endpoint origin.prepared) (C : Segment X X W') (receipt : RegularPrefixReceipt C i p)
      (BW : PacketRegimeWitness W'.field.core) (HW : StageHistory origin.prepared W'.slots BW) (ν : ℕ → ℕ)
      (U' D : Endpoint origin.prepared) (VV : Segment HW.endpoint U' D) (r : ℕ) (M : Layout VV 0 r)
      (ok : M.Regular) (profile : PrefixData U') (ρ : ℕ → ℝ),
      StrictMono ν ∧ HW.oldFree = W'.oldFree ∧ BW.point = W'.anchors.point ∘ ν ∧
      HW.endpoint.index = W'.index ∘ ν ∧ W'.Earlier HW.endpoint ∧
      HW.endpoint.instructions = W'.instructions ++ [.select, .adjust] ∧
      (∀ c ∈ C.changes, c.Structural) ∧ VV.retention.Closed VV.clock ∧ VV.StoredStart ∧
      Nonempty (BoundedTaylorReading D (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots) p) ∧
      PrefixInvariant VV profile ρ (p-1) ∧
      M.Bounds (VV.hitScale ρ) (p-1) (profile.powers profile.shape.length) none ∧
      (∀ a, 0 < VV.hitScale ρ a) ∧ Tendsto (VV.hitScale ρ) atTop (𝓝 0) ∧
      (∃ N : ℕ, 0 < N ∧ ∀ᶠ a in atTop,
        (min 1 |X.samples i (C.index (ν (VV.index a)))|)^N ≤ VV.hitScale ρ a) ∧ VV.KeepsRoom ρ ∧
      VV.retention.NoQuietStores ∧
      (∃ (c K : ℝ) (pw : ℕ), 0 < c ∧ 0 < K ∧
        VV.retention.StartRoomAlongWith (U'.indexAt D VV.earlier) (VV.hitScale ρ) c pw ∧
        ∀ᶠ a in atTop, dist (U'.anchors.point (U'.indexAt D VV.earlier a)) (VV.atStart (D.anchors.point a)) ≤
          K * VV.hitScale ρ a ^ (pw+1)) ∧
      (∃ (nzX : ¬ (X.slots i).core.tree.array.IsZero)
        (nzD : ¬ (D.slots (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots)).core.tree.array.IsZero)
        (μ : ℕ → ℝ),
        (∀ a, D.leadingSize (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots) nzD a =
          X.leadingSize i nzX (C.index (ν (VV.index a))) * μ a ^ p) ∧
        Tendsto (fun a => μ a / VV.hitScale ρ a) atTop (𝓝 1)) ∧
      (∃ zIdx : ℕ → ℕ, StrictMono zIdx ∧ (∀ a, s (zIdx a) = C.index (ν (VV.index a))) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in atTop, c * |Z.samples j (zIdx a)| ≤ VV.hitScale ρ a ^ (2*l)) ∧
      VV.ReferenceAligned := by
  obtain ⟨W', U', D, C, receipt, VV, r, M, ok, profile, ρ, structural, -, closedV, stored, ⟨reading⟩, invariant,
    bounds, positiveV, decay, ⟨N, hN, powerWidth⟩, roomV, quietV, -, -, ⟨nzX, nzD, μ, factor, ratio⟩,
    ⟨zIdx, hz, sz, c₀, hc₀, low⟩⟩ :=
    h.closed_bounded_lift (origin := origin) high order S resp positive nz K₀ hK₀ often calculus fixed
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
  obtain ⟨here, pairs⟩ := closedWs.frontStage_pairs
  -- the copy
  obtain ⟨W'', U'', D', VV', ν, τ, hν, q, beforeW, _, instrW, instrU, closed', _, _, changes',
    _, ⟨x, sx, start, sidx⟩, geo, stages, aligned⟩ :=
    Ws.end_slot_copy calculus regS.1 here pairs names
  have receiptW := q.physical
  obtain ⟨BW, HW, hW, oldW, pointsW, indexW⟩ := receiptW
  subst hW
  have receiptU := start
  obtain ⟨BU, HU, hU, _, _, _⟩ := receiptU
  subst hU
  have receiptD := q.final
  obtain ⟨BD, HD, hD, _, pointsD, _⟩ := receiptD
  subst hD
  have qcopy := q
  obtain ⟨physical, _, hτ, _, _, _, hd, _, index, _, map, _, position, node, free, slot⟩ := qcopy
  -- the hits, the layout and the admission of the copy
  have hits' := q.hits hν regS.1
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
    rw [instrU, Factors.named_select_adjust]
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
  obtain ⟨profile', inv', bounds'⟩ := geo.prefix_replay calculus invS boundsS regM physical start q.final hτ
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
    exact slot_val_heq Ws.retention.slot VV'.retention.slot rfl (congrArg (· + 1) hd) slot
      (C.outputSlot i receipt.hits.slots) (C.outputSlot i receipt.hits.slots) HEq.rfl
  have reading' : BoundedTaylorReading HD.endpoint (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots) p :=
    ⟨reading.nonzero, reading.value, reading.analytic, reading.coefficient, reading.direction, reading.top,
      reading.top_nonzero, reading.gamma, reading.survives, reading.argument, reading.derivatives⟩
  have nzD' : ¬ (HD.endpoint.slots (VV'.outputSlot (C.outputSlot i receipt.hits.slots) regM.1.slots)).core.tree.array.IsZero := by
    rw [hslot]
    exact nzD
  have hidx : ∀ a, ν (VV'.index a) = VV.index (τ a) := fun a => congrFun index a
  refine ⟨W', C, receipt, BW, HW, ν, HU.endpoint, HD.endpoint, VV', r, M', regM, profile', ρ',
    hν, oldW, pointsW, indexW, beforeW, instrW, structural, closed', stored', ⟨hslot ▸ reading'⟩, inv', bounds',
    fun a => by rw [width]; exact positiveV _, ?_, ⟨N, hN, ?_⟩, keeps', Retention.noQuietStores_of_count _ names,
    ⟨cS, 1, pwS, hcS, one_pos, roomS, ?_⟩, ⟨nzX, nzD', μ ∘ τ, fun a => ?_, ?_⟩,
    ⟨zIdx ∘ τ, hz.comp hτ, fun a => ?_, c₀, hc₀, ?_⟩, alignedV⟩
  · exact (decay.comp hτ.tendsto_atTop).congr fun a => (width a).symm
  · filter_upwards [hτ.tendsto_atTop.eventually powerWidth] with a ha
    rw [width, hidx]
    exact ha
  · filter_upwards [units'] with a ha
    have e : VV'.atStart (HD.endpoint.anchors.point a) =
        HU.endpoint.anchors.point (HU.endpoint.indexAt HD.endpoint VV'.earlier a) := aligned a
    rw [e, dist_self]
    exact mul_nonneg zero_le_one (pow_nonneg ha.1.le _)
  · show HD.endpoint.leadingSize _ nzD' a = X.leadingSize i nzX (C.index (ν (VV'.index a))) * μ (τ a) ^ p
    rw [leadingSize_on_fields pointsD _ _ hslot nzD nzD' a, factor (τ a), hidx]
  · exact (ratio.comp hτ.tendsto_atTop).congr fun a => by
      show μ (τ a) / VV.hitScale ρ (τ a) = μ (τ a) / VV'.hitScale ρ' a
      rw [width]
  · rw [Function.comp_apply, sz (τ a), hidx]
  · filter_upwards [hτ.tendsto_atTop.eventually low] with a ha
    rw [width]
    exact ha

#print axioms Endpoint.Earlier.Stores.on_fields
#print axioms Segment.StoredStart.on_copy
#print axioms Segment.StoredStart.asThickness
#print axioms projected.closed_bounded_lift_aligned

end InductionCases

end Hilbert16.CleanRoom
