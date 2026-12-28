import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AlignedBlockMember
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedCopyAdmission
import Hilbert16.CleanRoom.Tools.ClosedFreeResiduals
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.DirectFamilyCenter
import Hilbert16.CleanRoom.Tools.FrontNormalizedCopy
import Hilbert16.CleanRoom.Tools.LiftedMemberLayoutAt
import Hilbert16.CleanRoom.Tools.MeasuredCenterNear
import Hilbert16.CleanRoom.Tools.MeasuredCenterStart
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.NormalizedVisibleBlock
import Hilbert16.CleanRoom.Tools.PaddedEndpoint
import Hilbert16.CleanRoom.Tools.PaddedVisibleBlock
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.PhysicalAxisSelectedExit
import Hilbert16.CleanRoom.Tools.PhysicalReplayGeometry
import Hilbert16.CleanRoom.Tools.PhysicalSelectedBounds
import Hilbert16.CleanRoom.Tools.PhysicalSelectedCenter
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFamily
import Hilbert16.CleanRoom.Tools.PromotionSelectedMemberLayout
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.QuietKeepsRoom
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RelativeNearInsertion
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.SelectedCenterFloor
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SlottedBlockCopy
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomRoomIn
import Hilbert16.CleanRoom.Tools.UnboundedCenterRatio
import Hilbert16.CleanRoom.Tools.UnboundedClosedMember
import Hilbert16.CleanRoom.Tools.UnboundedFamilyCenter
import Hilbert16.CleanRoom.Tools.UnboundedResponse
import Hilbert16.CleanRoom.Tools.UnboundedResponseMembers
import Hilbert16.CleanRoom.Tools.UnboundedVisibleBlock
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.Retest.PrefixSupport
/-! # The closed members of the visible center at unbounded ratio

The normalized block of a visible response at unbounded ratio, selected along the
hits on which the transverse value keeps one sign, is copied onto the physical
section of the center. The copy is again a regular block with stored records,
bounds at every order, charges, the room about its final anchors and the unit at
its end, and the scalar of the center is visible along its hits; its start is
anchored at its completed hits. Its realizations are measured centers at their
own start anchors, so the block supplies the closed calibrated member along the
selection of the center, which is a selection of the hits of the response.
Source: `05-elimination.tex:233–262,383–401,636–673,818–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination LiftRequest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin)

private theorem named_after_selects {M : ℕ} (ps rest : List Instruction) (only : ∀ i ∈ rest, i = .select) :
    Factors.named M (ps ++ rest) = Factors.named M ps := by
  induction rest generalizing ps with
  | nil => simp
  | cons x xs ih =>
    have hx : x = .select := only x List.mem_cons_self
    subst hx
    have step := ih (ps ++ [.select]) (fun i hi => only i (List.mem_cons_of_mem _ hi))
    rw [show ps ++ Instruction.select :: xs = (ps ++ [.select]) ++ xs by simp, step]
    simp [Factors.named_append, Factors.remember]

private theorem copy_slot_val {a a' c c' : ℕ} (ha : a' = a) (hc : c' = c)
    {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'} (h : HEq g f) (x : Fin a) (x' : Fin a')
    (hx : x'.val = x.val) : (g x').val = (f x).val := by
  subst ha hc
  obtain rfl := eq_of_heq h
  rw [Fin.ext hx]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 20000000 in
/-- A visible response of the center at unbounded ratio supplies the closed
calibrated visible member along its hits: its normalized block, copied onto the
physical section of the center along the hits of one sign, is a closed block on
that section whose start is anchored at its completed hits. -/
theorem direct_member_of_unbounded_response
    (arrays : PureSelectedGraphArrays origin.prepared)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g)
    (solved : SolvedRoomCofinal origin.prepared)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    {I E : Endpoint origin.prepared} (C : Segment Q.Z I E) {q : ℕ} {L : Layout C 0 q}
    (response : C.VisibleResponse Q.j L) (seen : Visible Q.θ (Q.Z.samples Q.j))
    {nz : ¬ (E.slots (C.outputSlot Q.j response.regular.1.slots)).core.tree.array.IsZero}
    (unbounded : UnboundedRatio C response.regular.1 Q.j Q.multiple Q.w nz) :
    ClosedUnboundedMember Q.X Q.i Q.r Q.Z Q.j Q.multiple Q.clock Q.w C.index := by
  have hl : 0 < Q.multiple := Q.center.1.2.2.2.1
  have positive : 0 < Q.r := by have := Q.large; omega
  apply Reached.elim (Q.center.1.physical_selected_section_with_ancestor positive)
  intro U hU
  apply Reached.elim hU
  rintro K ⟨_, _, _, _, _, _, _, _, _, _, _, _, W₀, J₀, before, sec, tail, steps, only, _, _⟩
  -- the normalized block of the response
  obtain ⟨U₂, K₂, I₂, E₂, sec₂, C₂, u, L₂, reg₂, _, stores₂, closed₂, quiet₂, _, instrI, _,
    bounds₂, charged₂, unit₂, hu, index₂, room₂, _⟩ :=
    C.normalized_visible_block Q.j response sec before tail steps only
  have tailI : Instruction.SelectTail I₂.instructions := by
    rw [instrI]
    exact Instruction.SelectTail.of_section sec₂ (Instruction.select :: tail) (fun i hi => by
      rcases List.mem_cons.mp hi with h | h
      · exact h
      · exact only i h)
  let Bk := C₂.asThickness
  let Lk := L₂.asThickness
  have regK : Lk.Regular := L₂.asThickness_regular reg₂
  have validK := C₂.asThickness_valid reg₂.2.2.1
  have closedK : Bk.retention.Closed Bk.clock := closed₂
  have fixedK : Bk.FreeResidualsFixed := Bk.closed_free_residuals_fixed_of_closed solved closedK validK
  -- the hits on which the transverse value keeps one sign, and the copy
  obtain ⟨sg, pre, hpre, sign⟩ := Q.signed_floor_selection Bk.index
  obtain ⟨Hc, v, G, D, V', sd, _, B', τ, axis, hv, ⟨a, _, veq⟩, sel, _, _, _, _, height, fieldsD, parentD,
    closedB', clockB', _, dimB', hτ, qcopy, changesB', _, stages, aligned⟩ :=
    Q.center.1.closed_slotted_copy positive calculus Bk regK.1 closedK quiet₂ tailI pre hpre
  have physical := qcopy.physical
  have finalK := qcopy.final
  have refD := fieldsD
  obtain ⟨BI, HI, hI, _, _, _⟩ := fieldsD
  subst hI
  obtain ⟨BE, HE, hE, _, _, _⟩ := qcopy.final
  subst hE
  -- the layout and the admission of the copy
  have hits' : B'.Hits := qcopy.hits Hc.strict regK.1
  obtain ⟨M, _, _, _, hanchor, hsquare, hdomain, houtput, regOf⟩ := qcopy.layout hits' Lk regK
  have noScale : ∀ j d l (b : Space l) (u : Space 1) (γ : Space HI.endpoint.m)
      (strict : 0 < exponentOfCoordinates HI.endpoint.m γ) p positive
      (v : Option (PacketFormula d (l+1) HI.endpoint.m HI.endpoint.k)),
      B'.changes[j]? = some (.scaling d b u γ strict p positive v) →
      B'.ReferenceAdmission j (.scaling d b u γ strict p positive v) := by
    intro j d l b u γ strict p pos v h
    have e : B'.changes = Bk.changes := eq_of_heq changesB'
    rw [e] at h
    exact False.elim (C₂.asThickness_noScaling j _ h)
  have validB' : ∀ j c, B'.changes[j]? = some c → B'.validChange j c :=
    Segment.valid_on_copied_references fixedK validK calculus physical refD changesB' qcopy.node qcopy.free
      qcopy.position stages noScale
  have regM : M.Regular := regOf validB'
  -- the scalar of the center along the hits of the copy
  let i' := Hc.selectedSlot Q.j
  have samplesEq : Hc.lower.samples i' = Q.Z.samples Q.j ∘ Hc.selection := physical.samples_eq i' rfl
  let σ : ℕ → ℝ := fun c => min 1 |Q.Z.samples Q.j (C₂.clock c)|
  let σ' : ℕ → ℝ := fun c => min 1 |Hc.lower.samples i' (B'.clock c)|
  have hitsRel : ∀ c, Hc.selection (B'.index c) = Bk.index (τ c) := fun c => congrFun qcopy.index c
  have width : ∀ c, B'.hitScale σ' c = Bk.hitScale σ (τ c) := by
    intro c
    show min 1 |Hc.lower.samples i' (B'.index c)| = min 1 |Q.Z.samples Q.j (Bk.index (τ c))|
    rw [samplesEq, Function.comp_apply, hitsRel]
  have bounds' : ∀ order : ℕ, ∃ powers : Powers, M.Bounds (B'.hitScale σ') order powers none := by
    intro order
    obtain ⟨powers, bnd⟩ := bounds₂ order
    have bT : Lk.Bounds (Bk.hitScale σ) order powers none := bnd
    have bM := Lk.selected_member_bounds physical M τ hτ hanchor hsquare hdomain houtput bT
    refine ⟨powers, ?_⟩
    have e : B'.hitScale σ' = Bk.hitScale σ ∘ τ := funext width
    rw [e]
    exact bM
  have stores' : B'.StoresRecords := qcopy.stores (C₂.asThickness_stores stores₂)
  have quiet' : B'.retention.NoQuietStores := Retention.noQuietStores_of_count _ dimB'
  -- the stored names of the copied start are those of the start
  have named : ∀ N, Factors.named N HI.endpoint.instructions = Factors.named N I₂.instructions := by
    obtain ⟨U₀, K₀, _, sec₀, _, rest, stepsI, onlyI, _, stepsG, _⟩ := parentD
    intro N
    rw [sd.2.2.2.2, stepsG, stepsI, sec₀.2.2.2.2, named_after_selects _ rest onlyI]
    simp [Factors.named_append, Factors.remember]
  have chK : Bk.chargesAtHits σ := by
    intro γ mem
    change γ ∈ Factors.inventory I₂.F I₂.instructions (C₂.changes.map Change.asThickness) at mem
    rw [Change.asThickness_inventory] at mem
    exact charged₂ γ mem
  have charged' : B'.chargesAtHits σ' := qcopy.charges_end named width chK
  -- the unit at the end of the copy
  obtain ⟨j', hj', unitV⟩ := unit₂.selected_fields hτ finalK
  have hslot : j' = B'.outputSlot i' regM.1.slots := by
    apply Fin.ext
    have v1 : j'.val = (C₂.outputSlot Q.j reg₂.1.slots).val := (Fin.heq_ext_iff rfl).mp hj'
    rw [v1]
    simp only [Segment.outputSlot, Fin.val_castLE]
    have dimZ : Hc.lower.d + 1 = Q.Z.d + 1 := by
      obtain ⟨_, _, eq, _, _, _⟩ := physical
      rw [← eq]
      rfl
    exact (copy_slot_val dimZ (congrArg (· + 1) qcopy.hd) qcopy.slot Q.j i' rfl).symm
  have unit' : HE.endpoint.UnitAt (B'.outputSlot i' regM.1.slots) := hslot ▸ unitV
  -- the visibility along the selection of the center
  let θ' := alongFloor Q.θ Hc.selection Hc.strict
  have seen' : Visible θ' (Hc.lower.samples i') := by
    rw [samplesEq]
    exact seen.reindex Hc.selection Hc.strict
  -- the padded copy, anchored at its completed hits
  have room' : B'.KeepsRoom σ' := qcopy.keepsRoom width (C₂.asThickness_keepsRoom room₂)
  obtain ⟨_, regP, _, _, closedP, quietP, _, _, _, _, _, indexP, _, _⟩ :=
    B'.padded_block regM i' stores' closedB' quiet' bounds' charged' unit'
  let Pb := B'.asThickness.padded
  have alignedB' : B'.ReferenceAligned := Eventually.of_forall aligned
  have alignedP : Pb.ReferenceAligned := Segment.ReferenceAligned.padded (C := B'.asThickness) alignedB'
  have roomP : Pb.KeepsRoom σ' := B'.asThickness.padded_keepsRoom (B'.asThickness_keepsRoom room')
  obtain ⟨Kv, _, hK⟩ := id seen'
  have startClock : StrictMono (HI.endpoint.indexAt (HE.endpoint.padAfter HI.endpoint.path.length) Pb.earlier) :=
    Endpoint.indexAt_strictMono _
  have indexStrict : StrictMono Pb.index := closedP.strictMono.comp startClock
  have visibleRoom : ∀ᶠ c in atTop, θ'.value (Pb.index c) ^ Kv ≤ Pb.hitScale σ' c := by
    filter_upwards [indexStrict.tendsto_atTop.eventually hK] with c h1
    show θ'.value (Pb.index c) ^ Kv ≤ min 1 |Hc.lower.samples i' (Pb.index c)|
    exact le_min (pow_le_one₀ (θ'.positive _).le (θ'.small _)) h1
  have blockStart : Pb.retention.StartRoomAlong
      (HI.endpoint.indexAt (HE.endpoint.padAfter HI.endpoint.path.length) Pb.earlier ∘ id)
      (θ'.value ∘ Pb.clock ∘ (HI.endpoint.indexAt (HE.endpoint.padAfter HI.endpoint.path.length) Pb.earlier ∘ id)) := by
    apply Pb.aligned_startRoomAlong alignedP roomP tendsto_id (K := Kv)
    filter_upwards [visibleRoom] with c h2
    exact ⟨(θ'.positive _).le, θ'.small _, h2⟩
  obtain ⟨pwB, oneB, blockRoom⟩ := blockStart.roomIn (startClock.comp strictMono_id)
    (fun _ => θ'.positive _) (fun _ => θ'.small _) closedP.starts.retained_free_mem
  -- the transverse value along the copy
  have signedG : ∀ c, G.anchors.point c sd.transverseIndex = Q.w (Hc.selection (Pb.clock c)) := by
    intro c
    have hc : Pb.clock c = c := congrFun clockB' c
    rw [hc, sel]
    exact height c
  have fixedSign : ∀ c, Q.w (Hc.selection (Pb.clock c)) =
      lateralSign sg * Q.θ.value (Hc.selection (Pb.clock c)) := by
    intro c
    have hc : Pb.clock c = c := congrFun clockB' c
    rw [hc, sel, veq]
    exact sign (a c)
  -- the ratio along the hits of the copy
  have ratio₀ := unboundedRatio_sample_small response.regular.1 hl Q.transverse.1 response.unit unbounded
  have hrel : ∀ c, Hc.selection (B'.index c) = C.index (u (τ c)) := by
    intro c
    exact (hitsRel c).trans (congrFun index₂ (τ c))
  have hσ : StrictMono (u ∘ v) := hu.comp hv
  refine ClosedUnboundedMember.of_selection hσ ?_ (Q.direct_family_center arrays library retest solved axis θ'
    (fun _ => rfl) sd Pb (refs := M.records) (plan := []) closedP quietP signedG fixedSign oneB blockRoom
    blockStart ?_)
  · rw [sel]
    funext c
    exact congrFun index₂ (v c)
  intro J p vv countJ hvv adm through _ _ w wreg _ cmp half _
  obtain ⟨cJ, hcJ, _⟩ := p.missing_unique countJ
  have count : HI.endpoint.d = J.d := through.2.2 rfl
  have floor := Pb.aligned_floor_at alignedP countJ hcJ hvv.tendsto_atTop (v := vv)
    (fun c => adm.toReplays.hits c) half
  have cmp' : ComparableLogs (w.current J ∘ J.anchors.point) (θ'.value ∘ (B'.index ∘ vv)) := by
    change ComparableLogs _ (θ'.value ∘ (Pb.index ∘ vv)) at cmp
    rw [indexP] at cmp
    exact cmp
  have ratio : Tendsto (fun c => |Hc.lower.samples i' (B'.index (vv c))| /
      (θ'.value (Pb.index (vv c)) / 2) ^ (2*Q.multiple)) atTop (𝓝 0) := by
    have comp := ratio₀.comp (hu.comp (hτ.comp hvv)).tendsto_atTop
    refine comp.congr fun c => ?_
    have hs := congrFun samplesEq (B'.index (vv c))
    have hp := congrFun indexP (vv c)
    change |Q.Z.samples Q.j (C.index (u (τ (vv c))))| / (Q.θ.value (C.index (u (τ (vv c)))) / 2) ^ (2*Q.multiple) =
      |Hc.lower.samples i' (B'.index (vv c))| / (Q.θ.value (Hc.selection (Pb.index (vv c))) / 2) ^ (2*Q.multiple)
    rw [hs, hp, Function.comp_apply, hrel]
  obtain ⟨powers, h⟩ := B'.block_measured_center solved calculus arrays regM i' stores' closedB' quiet' bounds'
    charged' unit' seen' hvv adm through count countJ hcJ w wreg cmp' (e := 2*Q.multiple)
    (δ := fun c => θ'.value (Pb.index (vv c)) / 2) (fun c => div_pos (θ'.positive _) two_pos) floor ratio
    (max 3 2)
  refine ⟨powers, fun accuracy => (h accuracy).elim fun E ⟨M₀, Mℓ, meas⟩ => E.reached _ ⟨M₀, 1, Mℓ, ?_⟩⟩
  exact meas.toStart adm.starts
    (meas.start_error alignedP (hvv.tendsto_atTop.comp (Endpoint.indexAt_strictMono M₀.earlier).tendsto_atTop))

#print axioms direct_member_of_unbounded_response

end Hilbert16.CleanRoom.InductionCases.PromotionCall

namespace Hilbert16.CleanRoom.InductionCases
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}

/-- The closed calibrated members of the visible center at unbounded ratio, from
the selected graph arrays, the relative primitive library, the finite retests and
the cofinal solved rooms. Source: `05-elimination.tex:233–262,383–401,818–869,984–1015`. -/
theorem closed_unbounded_members (arrays : PureSelectedGraphArrays origin.prepared)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g)
    (solved : SolvedRoomCofinal origin.prepared) : ClosedUnboundedMembers origin := by
  intro given X i r δ high act Z j l s w θ center seen I E C q L response nz unbounded
  have hl : 0 < l := center.1.2.2.2.1
  have trans : transverse (.visible δ) s w θ :=
    transverse_of_unboundedRatio j l hl (.visible δ) s w θ center.2.1 seen C response.regular.1 response.unit
      nz unbounded
  let Q : PromotionCall origin := ⟨X,i,r,.visible δ,given,high,act,Z,j,l,s,w,θ,center,trans⟩
  exact Q.direct_member_of_unbounded_response arrays library retest solved given.1 C response seen unbounded

#print axioms closed_unbounded_members

end Hilbert16.CleanRoom.InductionCases
