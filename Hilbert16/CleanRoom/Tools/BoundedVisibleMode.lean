import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BackgroundClosure
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.BoundedExit
import Hilbert16.CleanRoom.Tools.BoundedPhysicalCosts
import Hilbert16.CleanRoom.Tools.BoundedPlainVisibleComposition
import Hilbert16.CleanRoom.Tools.CenterChartCases
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedBoundedLift
import Hilbert16.CleanRoom.Tools.ClosedCharges
import Hilbert16.CleanRoom.Tools.ClosedFreeResiduals
import Hilbert16.CleanRoom.Tools.ClosedHits
import Hilbert16.CleanRoom.Tools.ClosedReaders
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedChargeComposition
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.LiteralSlots
import Hilbert16.CleanRoom.Tools.PhysicalWidthControl
import Hilbert16.CleanRoom.Tools.PlainPrefixVisible
import Hilbert16.CleanRoom.Tools.PlainTerminalProfile
import Hilbert16.CleanRoom.Tools.PrefixWidthTransfer
import Hilbert16.CleanRoom.Tools.PromotionFinalOrders
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.ResponseCutLayout
import Hilbert16.CleanRoom.Tools.ResponseOnCut
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.SelectedTaylorReading
import Hilbert16.CleanRoom.Tools.StartRoomAlongWith
import Hilbert16.CleanRoom.Tools.StoredStartRecords
import Hilbert16.CleanRoom.Tools.UnboundedResponse
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.VisibleChartAssembly
import Hilbert16.CleanRoom.Tools.VisibleComposedSegment
/-! # The visible mode of the bounded case

The lift on a closed start keeps the room of the response, is controlled at every
order in the scale of the original samples and stores its records; composed with
the structural prefix it is a visible prefix which reads the bounded Taylor
expansion of the original slot.
Source: `05-elimination.tex:69–98,233–262,383–401,750–816,1022–1036`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- A room in one scale is a room in any scale of which a fixed power is below it. -/
theorem Segment.KeepsRoom.of_power_le {X I E : Endpoint source} {C : Segment X I E} {ρ₁ ρ₂ : ℕ → ℝ}
    (keeps : C.KeepsRoom ρ₁) {N : ℕ}
    (le : ∀ᶠ a in atTop, 0 ≤ C.hitScale ρ₂ a ∧ C.hitScale ρ₂ a ^ N ≤ C.hitScale ρ₁ a) :
    C.KeepsRoom ρ₂ := by
  obtain ⟨c, p, hc, room⟩ := keeps
  refine ⟨c, N * p, hc, ?_⟩
  filter_upwards [room, le] with a h hl x near
  apply h x
  calc dist x (E.field.freeInput (E.anchors.point a)) < c * C.hitScale ρ₂ a ^ (N * p) := near
    _ = c * (C.hitScale ρ₂ a ^ N) ^ p := by rw [pow_mul]
    _ ≤ c * C.hitScale ρ₁ a ^ p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hl.1 _) hl.2 p) hc.le

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A visible prefix followed by a calculation which starts on the end of the prefix
itself and is a visible prefix of the output slot of the prefix composes to a visible
prefix; a property of the final output slot passes to the composite.
Source: `05-elimination.tex:69–98,627–635,793–816,1022–1036`. -/
theorem composedPrefix_of_plain_response (calculus : Packages.FormulaPacketClosure source)
    {X I E D : Endpoint source} (i : Fin (X.d+1)) {C : Segment X I E} {r : ℕ} {L : Layout C 0 r}
    (ready : C.VisiblePrefix i L) (active : 0 < C.shape.length)
    {S : Segment E E D} (plain : S.Plain) {r' : ℕ} {L' : Layout S 0 r'}
    (resp : S.VisiblePrefix (C.outputSlot i ready.regular.1.slots) L')
    (positive : ∀ᶠ a in atTop, X.samples i a ≠ 0) (small : Tendsto (X.samples i) atTop (𝓝 0))
    (Pr : ∀ D : Endpoint source, Fin (D.d+1) → Prop)
    (atEnd : Pr D (S.outputSlot (C.outputSlot i ready.regular.1.slots) resp.regular.1.slots)) :
    ∃ (J : Endpoint source) (W : Segment X J D) (r'' : ℕ) (M : Layout W 0 r'') (pre : W.VisiblePrefix i M),
      0 < W.shape.length ∧ Pr D (W.outputSlot i pre.regular.1.slots) := by
  have hitsC := ready.regular.1
  have hitsS := resp.regular.1
  obtain ⟨Q,controlS⟩ := resp.control 0
  obtain ⟨Dp,controlP⟩ := ready.control 0
  have unitsS : ∀ᶠ a in atTop,
      0 < S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|) a ∧
      S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|) a ≤ 1 := by
    filter_upwards [(hitsC.strict.comp hitsS.strict).tendsto_atTop.eventually positive] with a ha
    change 0 < min 1 |E.samples (C.outputSlot i hitsC.slots) (S.index a)| ∧
      min 1 |E.samples (C.outputSlot i hitsC.slots) (S.index a)| ≤ 1
    rw [InductionCases.Segment.samples_hit C hitsC i]
    exact ⟨lt_min one_pos (abs_pos.mpr ha),min_le_left _ _⟩
  have boundsS := controlS.2.2.2.2
  have roomS := L'.cut_room boundsS (Eventually.of_forall (L'.assemble_anchor hitsS)) unitsS le_rfl
  have jacS : L'.JacobianBound id L'.anchor
      (S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|))
      (Q.powers Q.shape.length).inverseJacobian := by
    obtain ⟨_,_,_,K,_,_,_,hK,near⟩ := boundsS
    exact ⟨K,hK,near.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩⟩
  let W := C.extend S
  have hitsW : W.Hits := hitsC.extend hitsS plain
  have hin : W.input = C.input ∘ S.input := by
    rw [Segment.extend_input,plain.input]
  have map : ∀ x ∈ D.field.core.realDomain, W.input x = C.input (S.input x) := fun x _ => congrFun hin x
  have clock : W.index = C.index ∘ S.index := by
    rw [Segment.extend_index,plain.index]
  have frees : ∀ j, W.oldFree j = S.oldFree (C.oldFree j) := fun j => Fin.ext (by rw [plain.oldFree]; rfl)
  have names : (W.outputSlot i hitsW.slots).val =
      (S.outputSlot (C.outputSlot i hitsC.slots) hitsS.slots).val :=
    congrArg Fin.val (Segment.extend_outputSlot_of_plain C S plain i hitsC.slots hitsS.slots hitsW.slots)
  have valid : ∀ j c, W.changes[j]? = some c → W.validChange j c :=
    Segment.extend_valid_retested C S active ready.regular.2.2.1 resp.regular.2.2.1 (fun j fresh => by
      rw [plain.1] at fresh
      exact (fresh (Retention.identity_position_mem E j)).elim)
  have recipe : W.retention.Closed W.clock := ready.recipe
  have whole : W.noRestriction := Segment.extend_no_restriction C S ready.regular.2.1 resp.regular.2.1
  have stores : W.StoresRecords := ready.stores.extend S
  have count : W.retention.addedCount = W.promotionCount := by
    have h₁ := L.addedCount_eq
    have h₂ := L'.addedCount_eq
    have h₃ := Retention.addedCount_size S.retention
    have h₄ := ready.regular.count
    have h₅ := resp.regular.count
    have h₆ := Segment.extend_promotion_count C S
    change C.retention.addedCount = (C.extend S).promotionCount
    omega
  have posC : ∀ᶠ a in atTop, 0 ≤ C.hitScale (fun a => min 1 |X.samples i (C.clock a)|) a :=
    Eventually.of_forall fun a => le_min zero_le_one (abs_nonneg _)
  have posS : ∀ᶠ a in atTop,
      0 ≤ S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|) a :=
    Eventually.of_forall fun a => le_min zero_le_one (abs_nonneg _)
  have first := controlP.chargesAtHits posC
  have secondE := controlS.chargesAtHits posS
  have scale : S.hitScale (C.hitScale (fun a => min 1 |X.samples i (C.clock a)|)) =
      S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|) := by
    funext a
    change min 1 |X.samples i (C.index (E.indexAt D S.earlier a))| =
      min 1 |E.samples (C.outputSlot i hitsC.slots) (S.clock (E.indexAt D S.earlier a))|
    rw [plain.2,InductionCases.Segment.samples_hit C hitsC i]
    rfl
  have second : S.chargesAtHits (C.hitScale (fun a => min 1 |X.samples i (C.clock a)|)) := by
    unfold Segment.chargesAtHits
    rw [scale]
    exact secondE
  have charges : W.chargesAtHits (fun a => min 1 |X.samples i (W.clock a)|) :=
    Segment.chargesAtHits.extend_plain C S plain hitsS _ first second
  obtain ⟨r'', M, pre⟩ := visiblePrefix_of_composed_parts calculus i ready L' resp.regular jacS roomS resp.room
    W hitsW map clock frees valid recipe ready.quiet whole stores count charges positive small
  refine ⟨I, W, r'', M, pre, lt_of_lt_of_le active (Segment.extend_shape_length C S), ?_⟩
  have slotEq : W.outputSlot i pre.regular.1.slots =
      S.outputSlot (C.outputSlot i ready.regular.1.slots) resp.regular.1.slots := Fin.ext names
  rw [slotEq]
  exact atEnd

section placement

variable {origin : RootCertificate P A}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The visible mode of the bounded case. The structural prefix is a visible prefix
of the original scalar; the lift on its closed start is a visible prefix of the
output slot of the prefix, controlled at every order in the scale of the original
samples, of which a fixed power is below its own hit scale; the two compose to a
visible prefix which reads the bounded Taylor expansion of the original slot.
Source: `05-elimination.tex:233–262,383–401,750–816,1022–1036`. -/
theorem InductionCases.boundedVisiblePlacement (solved : SolvedRoomCofinal origin.prepared) :
    InductionCases.BoundedVisiblePlacement origin := by
  intro given X i r δ high run Z j l s w θ call seen I E C q L response nz small
  have calculus := given.1
  have positive : ∀ᶠ a in atTop, Z.samples j a ≠ 0 := by
    obtain ⟨K,_,bound⟩ := seen
    exact bound.mono fun a ha => abs_pos.mp ((pow_pos (θ.positive a) K).trans_le ha)
  have positiveX : ∀ᶠ a in atTop, X.samples i a ≠ 0 := by
    obtain ⟨K,_,bound⟩ := run.1
    exact bound.mono fun a ha => abs_pos.mp ((pow_pos (δ.positive a) K).trans_le ha)
  have smallX : Tendsto (X.samples i) atTop (𝓝 0) := run.2.2.1.samples_tends_zero run.2.1 calculus
  obtain ⟨K₀,hK₀,often⟩ := small
  obtain ⟨W',U',Dv,B,receipt,V,rv,M,ok,profile,ρ,structural,_,closedV,saved,reading,invariant,bounds,
      positiveV,decay,⟨N,_,powerWidth⟩,roomV,quietV,liftSlices,_,_⟩ :=
    call.1.closed_bounded_lift (origin := origin) high run.2.2.1 C response positive nz K₀ hK₀ often calculus
      (closedResidualsFixed solved)
  have ready := InductionCases.regular_prefix_visible calculus B receipt structural run.2.2.1 run.2.1
    run.2.2.2.1 positiveX
  have hitsB := ready.regular.1
  have unitsρ : ∀ᶠ a in atTop, 0 < V.hitScale ρ a ∧ V.hitScale ρ a ≤ 1 := by
    filter_upwards [decay.eventually (ge_mem_nhds one_pos)] with a ha
    exact ⟨positiveV a, ha⟩
  obtain ⟨M₁, ok₁, orders⟩ :=
    M.all_orders_from_corrected ok invariant bounds (fun Y => Y.near_background_jets) decay unitsρ
  have floor : ∀ᶠ a in atTop,
      0 < V.hitScale (fun a => min 1 |W'.samples (B.outputSlot i ready.regular.1.slots) (V.clock a)|) a ∧
      V.hitScale (fun a => min 1 |W'.samples (B.outputSlot i ready.regular.1.slots) (V.clock a)|) a ≤ 1 ∧
      0 < V.hitScale ρ a ∧ V.hitScale ρ a ≤ 1 ∧
      (V.hitScale (fun a => min 1 |W'.samples (B.outputSlot i ready.regular.1.slots) (V.clock a)|) a)^N ≤
        V.hitScale ρ a := by
    filter_upwards [(hitsB.strict.comp ok.1.strict).tendsto_atTop.eventually positiveX, unitsρ, powerWidth]
      with a ha hu hw
    change 0 < min 1 |W'.samples (B.outputSlot i hitsB.slots) (V.index a)| ∧
      min 1 |W'.samples (B.outputSlot i hitsB.slots) (V.index a)| ≤ 1 ∧
      0 < V.hitScale ρ a ∧ V.hitScale ρ a ≤ 1 ∧
      (min 1 |W'.samples (B.outputSlot i hitsB.slots) (V.index a)|)^N ≤ V.hitScale ρ a
    rw [InductionCases.Segment.samples_hit B hitsB i]
    exact ⟨lt_min one_pos (abs_pos.mpr ha), min_le_left _ _, hu.1, hu.2, hw⟩
  have resp : V.VisiblePrefix (B.outputSlot i ready.regular.1.slots) M₁ := {
    regular := ok₁
    control := fun order => by
      obtain ⟨D', h⟩ := orders order
      exact ⟨D'.weakenWidth N, h.weakenWidthAtHits floor⟩
    recipe := closedV
    quiet := quietV
    room := roomV.of_power_le (N := N) (floor.mono fun _ h => ⟨h.1.le, h.2.2.2.2⟩)
    stores := saved.storesRecords }
  let Pr : ∀ D : Endpoint origin.prepared, Fin (D.d+1) → Prop :=
    fun D j => Nonempty (InductionCases.BoundedTaylorReading D j r)
  have transfer : ∀ {D : Endpoint origin.prepared} {t : ℕ → ℕ} (ht : StrictMono t) {U : Set (Space D.n)}
      {W : Set (Space D.k)} (cut : Stage.cuttable D.slots U W)
      (points : ∀ a, D.anchors.point (t a) ∈ productSet U W) (j : Fin (D.d+1)),
      Pr D j → Pr (D.selectedCut ht cut points).endpoint j := by
    intro D t ht U W cut points j rd
    exact rd.elim fun r => ⟨r.selectedCut ht cut points⟩
  have atEnd : Pr Dv (V.outputSlot (B.outputSlot i ready.regular.1.slots) resp.regular.1.slots) := reading
  have composed : ∃ (J D' : Endpoint origin.prepared) (W : Segment X J D') (r'' : ℕ) (M' : Layout W 0 r'')
      (pre : W.VisiblePrefix i M'), 0 < W.shape.length ∧ Pr D' (W.outputSlot i pre.regular.1.slots) ∧
        (Dv.history.chain.cutsKeepSlices → D'.history.chain.cutsKeepSlices) := by
    rcases closedV.unchanged_or_stage with ⟨same,hp,hs⟩ | ⟨here,closedPairs⟩
    · subst same
      obtain ⟨J,W,r'',M',pre,activeW,read⟩ :=
        composedPrefix_of_plain_response calculus i ready receipt.active ⟨eq_of_heq hp,hs⟩ resp
          positiveX smallX Pr atEnd
      exact ⟨J,Dv,W,r'',M',pre,activeW,read,id⟩
    · exact composedPrefix_of_retested_response calculus solved (replay_backgrounds_along solved)
        composed_charges_along i ready receipt.active resp here closedPairs positiveX smallX Pr transfer atEnd
  obtain ⟨J,D',W,r'',M',pre,activeW,⟨reading'⟩,keepsSlices⟩ := composed
  exact ⟨{
    I := J
    E := D'
    segment := W
    recordCount := r''
    layout := M'
    regular := pre.regular
    active := activeW
    reading := reading'
    roots := W.hitsOf_of_closed pre.regular.1 pre.recipe
    keepsSlices := fun cuts => keepsSlices (liftSlices cuts).2
    visible := fun _ => pre }⟩

/-- The lift of the visible center at a bounded transverse ratio, in the exact and
in the visible mode. Source: `05-elimination.tex:233–262,383–401,750–816`. -/
theorem InductionCases.boundedChartPlacement (solved : SolvedRoomCofinal origin.prepared) :
    InductionCases.BoundedChartPlacement origin :=
  InductionCases.boundedChartPlacement_of_visible (closedResidualsFixed solved)
    (InductionCases.boundedVisiblePlacement solved)

end placement

#print axioms Segment.KeepsRoom.of_power_le
#print axioms composedPrefix_of_plain_response
#print axioms InductionCases.boundedVisiblePlacement
#print axioms InductionCases.boundedChartPlacement

end Hilbert16.CleanRoom
