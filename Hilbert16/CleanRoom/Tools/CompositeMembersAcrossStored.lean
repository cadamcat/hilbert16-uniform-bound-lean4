import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.BoundaryLists
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AfterPlainReads
import Hilbert16.CleanRoom.Tools.AlignedRealizationReplay
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.BoundedCompositeChainReads
import Hilbert16.CleanRoom.Tools.BoundedCompositeLowerCall
import Hilbert16.CleanRoom.Tools.BoundedCompositeMemberCut
import Hilbert16.CleanRoom.Tools.BoundedCompositeReplay
import Hilbert16.CleanRoom.Tools.BoundedCompositeStoreFront
import Hilbert16.CleanRoom.Tools.BoundedCompositeValid
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompositeControlled
import Hilbert16.CleanRoom.Tools.CompositeMemberCounts
import Hilbert16.CleanRoom.Tools.CompositeMemberMeasured
import Hilbert16.CleanRoom.Tools.CompositeMemberWiring
import Hilbert16.CleanRoom.Tools.CompositeMembersAcross
import Hilbert16.CleanRoom.Tools.CompositeProfile
import Hilbert16.CleanRoom.Tools.CompositeRecordSplit
import Hilbert16.CleanRoom.Tools.CompositeWidthCharges
import Hilbert16.CleanRoom.Tools.CutPairedReplay
import Hilbert16.CleanRoom.Tools.FixedRoomAfterCut
import Hilbert16.CleanRoom.Tools.FrontStoreAllow
import Hilbert16.CleanRoom.Tools.FrontStoreAnchor
import Hilbert16.CleanRoom.Tools.LateAddedAlong
import Hilbert16.CleanRoom.Tools.LiftScale
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.PlainTerminalProfile
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.RealizationWidthStore
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.CleanRoom.Tools.StoreFrontReplay
import Hilbert16.CleanRoom.Tools.StoreFrontWidth
import Hilbert16.CleanRoom.Tools.StoredRecordReads
import Hilbert16.CleanRoom.Tools.TraceAnyLift
import Hilbert16.CleanRoom.Tools.TraceBlockLift
import Hilbert16.CleanRoom.Tools.TraceMaps
import Hilbert16.CleanRoom.Tools.TraceReplayedSegment
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.UniformPrefixPowers
/-! # The members of the composed family at a realization whose unit is not a name

At a realization of the composed block whose width has a unit which is not a
name, a member first stores the unit on the realization. When the store keeps
a weak closed start, the stored realization is admitted and such a start on the
clock after the store, and its width with the new name
as unit is the old width, regular, with its comparison and its room. The replay
on the stored chart calls the smaller family there; read from the realization,
the store followed by that replay keeps the added inputs, has the promotions,
the shapes, the admissible changes, the readings, the clock on the anchors and
the charges of the replay, and each member of the smaller family, cut to a
selected product at its end, gives a member of the composed family with one
store in front.
Source: `05-elimination.tex:598–605,636–673,750–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Layout

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At a realization of the composed block whose width has a unit which is not a
name, and on which the store of the unit keeps a weak closed start, each member
first stores the unit on the realization and replays the block on the stored
chart; the members of the smaller family at the realizations of the smaller block
then give the members of the composed family. -/
theorem composite_members_across_stored (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {X W' U D X' J I' V' : Endpoint source}
    -- the fixed prefix and the lift
    (C : Segment X X W') (plain : C.Plain) (hitsC : C.Hits) (dim : W'.n = X.n)
    (plainC : C.retention = Retention.identity X)
    (VV : Segment W' U D) (hitsV : VV.Hits) {q : ℕ} (Mℓ : Layout VV 0 q) {ρ : ℕ → ℝ} {ℓ : ℕ}
    (jacC : (C.plain_layout plain dim).JacobianBound id (C.plain_layout plain dim).anchor (fun _ => 1) 0)
    (jacM : Mℓ.JacobianBound id Mℓ.anchor (VV.hitScale ρ) ℓ)
    (hτ : StrictMono (C.index ∘ VV.index)) (δ : NumericalWidth)
    (visV : Visible (alongFloor δ (C.index ∘ VV.index) hτ) (VV.hitScale ρ)) (hpos : ∀ a, 0 < VV.hitScale ρ a)
    {i : Fin (X.d+1)} (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (visX : Visible (alongFloor δ (C.index ∘ VV.index) hτ) (X.leadingSize i nz ∘ (C.index ∘ VV.index)))
    (chargedC : C.chargesAtHits (fun a => min 1 (X.leadingSize i nz (C.clock a))))
    (chargedV : VV.chargesAtHits ρ) (quietV : VV.retention.NoQuietStores)
    (keptC : X.AnchorsKept W' C.earlier) (alignedV : VV.ReferenceAligned)
    -- the replays of the lift and of the smaller block
    {q₁ : Retention X X'} {t₁ : ℕ → ℕ} (R₁ : Segment X X' U) (closed₁ : q₁.Closed t₁)
    (ins₁ : VV.retention.sameInsertion q₁) (slots₁ : VV.retention.SlotsAlong q₁)
    (ret₁ : R₁.retention = C.retention.compose q₁) (rep₁ : VV.retention.ReplayedBy VV.clock q₁ C R₁)
    (maps₁ : VV.retention.AlongFree fun z =>
      q₁.project (X'.inputAt U R₁.earlier z) = X.inputAt W' C.earlier (VV.retention.project z))
    (clock₁ : ∀ᶠ a in atTop, t₁ (X'.indexAt U R₁.earlier a) = X.indexAt W' C.earlier (VV.clock a))
    (aligned₁ : R₁.ReferenceAligned)
    {q₂ : Retention X' J} {t₂ : ℕ → ℕ} (R₂ : Segment X J I') (B : Segment D I' V') (closed₂ : q₂.Closed t₂)
    (ins₂ : B.retention.sameInsertion q₂) (slots₂ : B.retention.SlotsAlong q₂)
    (ret₂ : R₂.retention = (R₁.extend VV.suffix).retention.compose q₂)
    (rep₂ : B.retention.ReplayedBy B.clock q₂ (R₁.extend VV.suffix) R₂)
    (maps₂ : B.retention.AlongFree fun z => q₂.project (J.inputAt I' R₂.earlier z) =
      X'.inputAt D (R₁.extend VV.suffix).earlier (B.retention.project z))
    (clock₂ : ∀ᶠ a in atTop, t₂ (J.indexAt I' R₂.earlier a) = X'.indexAt D (R₁.extend VV.suffix).earlier (B.clock a))
    (index : ∀ᶠ a in atTop, (R₂.extend B.suffix).index a = C.index (VV.index (B.index a)))
    (closedB : B.retention.Closed B.clock) (quietB : B.retention.NoQuietStores)
    (passive₂ : q₂.Passive) (passiveB : B.retention.Passive) (cnt₂ : J.n - X'.n = I'.n - D.n)
    (hk : J.k = I'.k) (freshEq : q₂.freshFree = B.retention.freshFree)
    (inputs₂ : J.KeepsFirstInputs I' R₂.earlier (J.n - X'.n))
    (storesW : (R₁.extend VV.suffix).StoresRecords)
    (closedR : R₂.retention.Closed R₂.clock) (noR₂ : R₂.noRestriction)
    (validR₂ : ∀ j c, R₂.changes[j]? = some c → R₂.validChange j c) (activeR₂ : 0 < R₂.shape.length)
    (paired : Instruction.SelectsBeforeCorrectionsUpToCuts (I'.instructions.drop J.path.length))
    (addedR : ∀ i ∉ range B.retention.position, ∃ l ∉ range R₂.retention.position,
      Change.preserves R₂.changes (InputPlace.ofIndex l) (InputPlace.ofIndex i))
    -- the clock of the smaller block and of the composed block
    {vB : ℕ → ℕ} (hvB : StrictMono vB)
    (alignedR : J.AnchorsKeptAlong I' R₂.earlier (I'.indexAt V' B.earlier ∘ vB))
    (alignedX : J.AnchorsKeptAlong V' (R₂.extend B.suffix).earlier vB)
    {pwB : ℕ} (oneB : 1 ≤ pwB)
    (roomB : RoomIn (I'.anchors.point ∘ (I'.indexAt V' B.earlier ∘ vB))
      ((alongFloor δ (C.index ∘ VV.index) hτ).value ∘ B.clock ∘ (I'.indexAt V' B.earlier ∘ vB)) pwB
      (frozenSlice I'.oldFree (I'.anchors.point ∘ (I'.indexAt V' B.earlier ∘ vB))) I'.field.core.realDomain)
    -- the references
    {r r' : ℕ} (refs : Fin r ↪ Fin (J.n + J.k))
    (hrefs : ∀ j, j ∈ range refs ↔ j ∉ range R₂.retention.position)
    {refsD : Fin r' ↪ Fin (I'.n + I'.k)} (refsB : ∀ c, c ∈ range refsD ↔ c ∉ range B.retention.position)
    (count : r = (R₂.changes.filter Change.isPromotion).length + r')
    -- the smaller family
    {planD : List (PendingStep I'.m I'.k)}
    (smaller : ∀ (K : Endpoint source) (out : Retention I' K) (v' : ℕ → ℕ), StrictMono v' →
      out.Admitted ((I'.indexAt V' B.earlier ∘ vB) ∘ v') →
      out.ClosedThroughFront (flag := .allow) ((I'.indexAt V' B.earlier ∘ vB) ∘ v') false → out.Anchored →
      ∀ u : StageWidth K, u.Regular K → u.moderateUnit K →
        ComparableLogs (u.current K ∘ K.anchors.point)
          ((alongFloor δ (C.index ∘ VV.index) hτ).value ∘ B.clock ∘ (I'.indexAt V' B.earlier ∘ vB) ∘ v') →
        StageWidth.hasRoom u K.oldFree →
        CoarseMembersAcross (VV.outputSlot (C.outputSlot i hitsC.slots) hitsV.slots) B refsD planD
          (I'.indexAt V' B.earlier ∘ vB) out v' u)
    -- the realization of the composed block
    {J₁ : Endpoint source} {p : Retention J J₁} {v : ℕ → ℕ} (hv : StrictMono v)
    (adm : p.Admitted ((J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v))
    (closedP : p.ClosedThroughFront (flag := .allow) ((J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v) false)
    (anchor : p.Anchored) (headI : ∃ i, I'.instructions[J.path.length]? = some i ∧ ¬ i.Opens)
    (w : StageWidth J₁) (regular : w.Regular J₁) (paid : w.moderateUnit J₁) (unnamed : ∀ i, w.unit ≠ .base i)
    (comp : ComparableLogs (w.current J₁ ∘ J₁.anchors.point)
      (δ.value ∘ (R₂.extend B.suffix).clock ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v))
    (room : StageWidth.hasRoom w J₁.oldFree) :
    CoarseMembersAcross i (R₂.extend B.suffix) refs
      (planD.map (cast (congrArg₂ PendingStep R₂.sameFlag.symm R₂.sameFree.symm)))
      (J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) p v w := by
  intro M order
  obtain ⟨iH, hiH, noH⟩ := headI
  have splitB : J.indexAt V' (R₂.extend B.suffix).earlier = J.indexAt I' R₂.earlier ∘ I'.indexAt V' B.earlier := by
    change J.indexAt V' (R₂.earlier.trans B.suffix.earlier) = _
    rw [Endpoint.indexAt_trans] <;> rfl
  -- the store of the unit on the realization
  have admW : Stage.wellFormed J₁.slots J₁.anchors w.unit := regular.1
  obtain ⟨ok, result, pay⟩ := (calculus.1 J₁).1 w.unit admW
  have pos := result.2.2.2 regular.2.1
  obtain ⟨can, _⟩ := pay pos
  obtain ⟨adm₂, closed₂P, _, _, _, _, _, _, comp₂⟩ :=
    adm.store_unit w regular paid admW ok pos can (closedP.storeRight_allow w.unit admW ok pos can) comp
  have hv₂ : StrictMono (v ∘ Retention.storeClock w.unit ok can) := hv.comp (Retention.storeClock_strict w.unit ok can)
  -- the replay on the stored realization and the call of the smaller family
  obtain ⟨_, _, _, _, _, _, _, _, _, HK, out, w'₂, G₂, g₂, u, hw'₂, admOut, closedOut, same₂, addedOut₂, time₂, retG₂,
    clockG₂, lenG₂, _, keepsG₂, pairs₂, shapesG₂, ⟨js, trace, instr⟩, anchors₂, ⟨j₀, namedU⟩, regU, _, expo₂, eqU₂,
    smallerAt⟩ :=
    bounded_composite_lower_call solved calculus arrays R₂ B closedR noR₂ paired hvB alignedR δ hτ index oneB roomB
      (Q := fun K out v' u => CoarseMembersAcross (VV.outputSlot (C.outputSlot i hitsC.slots) hitsV.slots) B refsD
        planD (I'.indexAt V' B.earlier ∘ vB) out v' u)
      (fun K out v' hv' admOut closedOut sameOut gK =>
        smaller K out v' hv' admOut closedOut
          ((anchor.storeRight w.unit admW ok pos can).descend sameOut R₂.earlier gK hiH noH))
      hv₂ adm₂ closed₂P ((anchor.storeRight w.unit admW ok pos can).firstCompared_compose closedR)
      (w.storedUnit admW ok pos can) (w.storedUnit_regular admW ok pos can regular) rfl comp₂
  obtain ⟨D', π', smallerAcc⟩ := smallerAt M order
  -- the powers fixed before the accuracy
  obtain ⟨sS, scaleAll⟩ := Segment.lift_scale_uniform (X := X) regular
    (y := (R₂.extend B.suffix).clock ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v) comp hτ visV hpos
  -- the store followed by the replay, read from the realization
  have closedT : p.Closed (flag := .allow) (J.indexAt I' R₂.earlier ∘ ((I'.indexAt V' B.earlier ∘ vB) ∘ v)) false := by
    have h := closedP.closedThrough.closed
    rw [splitB] at h
    exact h
  have init : (R₂.retention.compose p).Starts
      (R₂.clock ∘ (J.indexAt I' R₂.earlier ∘ ((I'.indexAt V' B.earlier ∘ vB) ∘ v))) :=
    Retention.Closed.starts_of_firstCompared (Retention.Closed.compose_closed (flag := .allow) solved closedR.weaken closedT)
      (anchor.firstCompared_compose closedR)
  set cG := R₂.clock ∘ (J.indexAt I' R₂.earlier ∘ ((I'.indexAt V' B.earlier ∘ vB) ∘ v)) with hcG
  set G := Segment.storeThen w.unit admW ok pos can G₂ (R₂.retention.compose p) cG init with hG
  have retG : G.retention = R₂.retention.compose p := rfl
  have clockG : G.clock = R₂.clock ∘ ((J.indexAt I' R₂.earlier ∘ (I'.indexAt V' B.earlier ∘ vB)) ∘ v) := rfl
  have shapeG : G.shape = G₂.shape := Segment.storeThen_shape w.unit admW ok pos can G₂ _ cG init
  have shapesG : List.Forall₂ (Shape.extended p.node p.free) R₂.shape G.shape := by
    rw [shapeG]
    exact List.Forall₂.imp (S := Shape.extended p.node p.free)
      (fun a b h => by cases a <;> cases b <;> exact h) shapesG₂
  let recs := List.ofFn fun j => p.position (refs j)
  have activeG : 0 < G.shape.length := shapesG.length_eq ▸ activeR₂
  have activeG₂ : 0 < G₂.shape.length := shapesG₂.length_eq ▸ activeR₂
  have nonempty := Segment.compositeProfile_nonempty G D' recs activeG
  have one : 1 ≤ max order 2 := le_max_of_le_right one_le_two
  obtain ⟨powers, _, _, family⟩ := Layout.composite_controlled calculus G D' recs (max order 2)
    (sS * ℓ + (D'.powers D'.shape.length).inverseJacobian + 0) π' one nonempty
  refine ⟨((G.compositeProfile D' recs).ordered G.retention).withPowers powers, π', fun accuracy => ?_⟩
  -- the member of the smaller family at a raised accuracy
  obtain ⟨pw, onePw, roomW⟩ := room
  obtain ⟨_, _, _, _, _, _, _, _, _, HE, C', e, L', front', widthD, hD, ownD, shapesD, roomD, recsD, fixedD⟩ :=
    smallerAcc (max accuracy (pw + 1))
  have front0 : front' = 0 := by
    rcases widthD with h | ⟨_, notBase, _⟩
    · exact h
    · exact absurd namedU (notBase j₀)
  subst front0
  have parts := hD
  obtain ⟨okD, ⟨clockC', nodeC, freeC, ordC, slotC, _⟩, _⟩ := parts
  have hitsC' : C'.Hits := okD.1
  -- the replay facts at the realization of the smaller block
  have passOut : out.Passive := admOut.toReplays.passive
  have same : out.sameInsertion p := storeRight_sameInsertion w.unit admW ok pos can same₂
  have atG : G.atStart = G₂.atStart := Segment.storeThen_atStart w.unit admW ok pos can G₂ _ cG init
  have mapsA : out.AlongFree fun z =>
      p.project (J₁.inputAt HK.endpoint G.earlier z) = J.inputAt I' R₂.earlier (out.project z) :=
    Segment.storeThen_maps w.unit admW ok pos can G₂ (R₂.retention.compose p) cG init R₂
      (trace.toTrace.maps R₂.earlier G₂.earlier)
  have matchOut : out.MatchesAlongFree := admOut.room
  have through : B.retention.AdmitsThrough out :=
    (Retention.Closed.admitsAll (flag := .allow) solved I'.path.length le_rfl closedOut.closedThrough.closed).admitsThrough
      B.retention
  have proj : ∀ z, C'.retention.project z = (B.retention.compose out).project z :=
    C'.retention.project_of_parts B.retention out ordC freeC
  have slots₃ : out.SlotsAlong p := storeRight_slots w.unit admW ok pos can trace.toTrace.slots
  have names := slots₃.names R₂.earlier.d_le
  have passFront : ∀ (x : Space (HK.endpoint.n + HK.endpoint.k)) (l : Fin J₁.n) (l' : Fin HK.endpoint.n),
      l'.val = l.val → l.val < J₁.n - J.n →
        J₁.inputAt HK.endpoint G.earlier x (Fin.castAdd J₁.k l) = x (Fin.castAdd HK.endpoint.k l') := by
    intro x l l' hl hlt
    exact (congrFun (congrFun atG x) (Fin.castAdd J₁.k l)).trans
      (trace.toTrace.passFront G₂.earlier x l l' hl hlt)
  have time : J₁.indexAt HK.endpoint G.earlier = Retention.storeClock w.unit ok can ∘ w'₂ := by
    rw [Segment.storeThen_indexAt w.unit admW ok pos can G₂ (R₂.retention.compose p) cG init, time₂]
  have hw' : StrictMono (Retention.storeClock w.unit ok can ∘ w'₂) :=
    (Retention.storeClock_strict w.unit ok can).comp hw'₂
  have anchors : ∀ᶠ a in atTop, J₁.inputAt HK.endpoint G.earlier (HK.endpoint.anchors.point a) =
      J₁.anchors.point ((Retention.storeClock w.unit ok can ∘ w'₂) a) := by
    filter_upwards [anchors₂] with a ha
    exact (congrFun atG _).trans ha
  have addedOut : out.KeepsAddedAt J₁ (Retention.storeClock w.unit ok can ∘ w'₂) :=
    Retention.KeepsAddedAt.of_rightStored w.unit admW ok pos can addedOut₂
  have clockMember := Segment.composite_member_index C VV R₂ B index hvB hv hw' G clockG time C' clockC'
  -- the cut of the smaller member
  obtain ⟨t, ht, Uc, Wc, cut, keeps, hitsQ, readsCS, mapQ, clockQ, inside, _⟩ :=
    Segment.bounded_composite_member_reads solved C hitsC plainC VV hitsV R₁ maps₁ R₂ B closedB maps₂ ret₁ ret₂ ins₁
      ins₂ slots₁ slots₂ G retG mapsA admOut closedOut same slots₃ C' hitsC' nodeC freeC ordC slotC clockMember
  -- the replay on the stored chart is admitted and charged in the stored width
  have cond : ∃ strict, (p.storeRight w.unit admW ok pos can).ClosedThrough (flag := .allow)
      (J.indexAt I' R₂.earlier ∘ ((I'.indexAt V' B.earlier ∘ vB) ∘ (v ∘ Retention.storeClock w.unit ok can))) strict := by
    refine ⟨false, ?_⟩
    have h := closed₂P.closedThrough
    rw [splitB] at h
    exact h
  have validG₂ := Segment.replayed_continuation_valid solved calculus R₂ G₂ noR₂ validR₂ same₂ passOut retG₂ pairs₂
    trace instr cond
  have charges₂ := Segment.composite_replay_width_charges C VV B R₁ R₂ closed₁ ins₁ rep₁ closed₂ ins₂ rep₂ quietV
    quietB keptC aligned₁ alignedV hvB alignedX clock₁ clock₂ index δ hτ nz visX visV hpos chargedC chargedV G₂ hv₂
    trace instr passOut noR₂ same₂ closed₂P (anchor.storeRight w.unit admW ok pos can).firstCompared pairs₂ hw'₂
    time₂ anchors₂ (w.storedUnit admW ok pos can)
    (w.storedUnit_regular admW ok pos can regular) comp₂
  have keptG₂ : (Retention.rightStored w.unit admW ok pos can).AnchorsKept HK.endpoint G₂.earlier := by
    show ∀ᶠ a in atTop, (Retention.rightStored w.unit admW ok pos can).inputAt HK.endpoint G₂.earlier
      (HK.endpoint.anchors.point a) = (Retention.rightStored w.unit admW ok pos can).anchors.point
        ((Retention.rightStored w.unit admW ok pos can).indexAt HK.endpoint G₂.earlier a)
    rw [time₂]
    exact anchors₂
  have charges : G.chargesAtHits (w.current J₁ ∘ J₁.anchors.point) :=
    Segment.storeThen_charges w admW ok pos can G₂ (R₂.retention.compose p) cG init regular paid keptG₂ charges₂
  have roomG : RoomIn J₁.anchors.point (w.current J₁ ∘ J₁.anchors.point) pw
      (frozenSlice G.retention.free J₁.anchors.point) J₁.field.core.realDomain := by
    obtain ⟨c, hc, ev⟩ := roomW
    refine ⟨c, hc, ev.mono fun a ha x hx => ha ⟨hx.1, fun j => ?_⟩⟩
    rw [← G.retention.oldFree j]
    exact hx.2 _
  -- the clock of the member along the composed block
  have clockG' : G.clock = R₂.clock ∘ ((J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v) := by
    rw [clockG, splitB] <;> rfl
  have aligned : ∀ v' : ℕ → ℕ, (J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v =
      J.indexAt V' (R₂.extend B.suffix).earlier ∘ v' → J.AnchorsKeptAlong V' (R₂.extend B.suffix).earlier v' := by
    intro v' hs
    have e : v' = vB ∘ v := by
      funext a
      exact ((Endpoint.indexAt_strictMono _).injective (congrFun hs a)).symm
    subst e
    exact alignedX.comp hv.tendsto_atTop
  -- the scale of the lift along the member
  have hitsS : (C'.extend (HE.endpoint.readingSegment ht cut keeps)).Hits :=
    hitsC'.extend (HE.endpoint.readingSegment_hits ht cut keeps) (HE.endpoint.readingSegment_plain ht cut keeps)
  have clockY : ∀ᶠ a in atTop, ((R₂.extend B.suffix).clock ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v)
      (J₁.indexAt _ (G.extend (C'.extend (HE.endpoint.readingSegment ht cut keeps)).suffix).earlier a) =
      (C.index ∘ VV.index) ((C'.extend (HE.endpoint.readingSegment ht cut keeps)).index a) := by
    refine Eventually.of_forall fun a => Eq.trans ?_ (congrFun clockQ a)
    exact (congrFun clockG' _).symm
  have scale := scaleAll (G.extend (C'.extend (HE.endpoint.readingSegment ht cut keeps)).suffix)
    hitsS.strict.tendsto_atTop clockY
  have slotsS : (C'.extend (HE.endpoint.readingSegment ht cut keeps)).retention.SlotsAlong (q₂.compose p) :=
    Retention.slotsAlong_compose_of_parts slotC slots₂ slots₃
  obtain ⟨σR, rep⟩ := rep₂
  -- the facts of the replay which the composed member uses
  have keepsG : ∀ c ∈ G.changes, c.KeepsAdded (J₁.n - J.n) p.free :=
    Segment.storeThen_keepsAdded w.unit admW ok pos can G₂ (R₂.retention.compose p) cG init keepsG₂
  have countG : r = (G.changes.filter Change.isPromotion).length + r' := by
    rw [Segment.storeThen_promotions w.unit admW ok pos can G₂ (R₂.retention.compose p) cG init,
      ← Change.promotion_count_of_pairs (fun _ _ h => h.1.2.2.1) pairs₂]
    exact count
  have noG₂ : G₂.noRestriction := Segment.raised_noRestriction pairs₂ noR₂
  have eqU := Segment.storeThen_width_reads w admW ok pos can G₂ (R₂.retention.compose p) cG init regular eqU₂
  have expo : ∃ hm : HK.endpoint.m = J₁.m, ∀ i, u.exponent i = w.exponent (Fin.cast hm i) := expo₂
  -- the member of the composed family
  obtain ⟨L, measured, own, shapes, roomL, recsL⟩ :=
    Layout.composite_member_measured calculus C plain hitsC dim plainC VV hitsV Mℓ jacC jacM R₁ ret₁ ins₁ R₂ B ret₂
      ins₂ passive₂ passiveB cnt₂ hk freshEq inputs₂ maps₂ refs hrefs refsB same passOut
      G retG keepsG countG
      (fun S noS => Segment.extend_noRestriction G S.suffix
        (Segment.storeThen_noRestriction w.unit admW ok pos can G₂ _ cG init noG₂) noS)
      (fun S positionS validS => Segment.composite_member_valid_storeThen w.unit admW ok pos can R₂ G₂ cG init retG₂
        B S same₂ passOut pairs₂ keepsG₂ addedR positionS activeG₂ validG₂ validS)
      (fun S ordS readsS => Segment.composite_member_boundaryReads_afterPlain (R₁.extend VV.suffix) storesW B passiveB
        R₂ rep ins₂ ret₂ passOut same (J₁.history.storeSegment w.unit admW ok pos can) rfl G₂ cG init rfl pairs₂ S
        ordS readsS)
      shapesG mapsA matchOut through addedOut time anchors passFront names regular
      regU expo eqU charges onePw roomG clockG' aligned adm.starts ⟨vB ∘ v, hvB.comp hv, rfl⟩ hD ownD roomD recsD
      shapesD proj (lt_of_lt_of_le (Nat.lt_succ_self pw) (le_max_right _ _)) (le_max_left _ _) ht cut keeps hitsQ
      readsCS mapQ clockQ inside one_pos scale
      (fun h₁ h₂ => Segment.composite_member_output C VV R₁ ret₁ slots₁ R₂ ret₂ G retG _ slotsS i hitsC.slots
        hitsV.slots h₁.slots h₂.slots)
      (max order 2) (sS * ℓ + (D'.powers D'.shape.length).inverseJacobian + 0) one rfl nonempty family
  have lenG : G.changes.length = R₂.changes.length + 1 :=
    (congrArg List.length (Segment.storeThen_changes_eq w.unit admW ok pos can G₂ (R₂.retention.compose p) cG init)).trans
      (List.length_cons.trans (congrArg (· + 1) lenG₂))
  have hBs : B.suffix.changes.length = B.changes.length := rfl
  have start₁ : G.changes.length + (B.changes.length + 0) = (R₂.extend B.suffix).changes.length + 1 := by
    rw [Segment.extend_changes, List.length_append, List.length_map, lenG, hBs]
    omega
  have start₂ : G.changes.length + B.changes.length = (R₂.extend B.suffix).changes.length + 1 := by
    have := start₁
    omega
  rw [start₁] at measured
  rw [start₂] at shapes
  have widthQ : (G.extend (C'.extend (HE.endpoint.readingSegment ht cut keeps)).suffix).WidthFront w 1 :=
    Or.inr ⟨rfl, unnamed, _, rfl, rfl⟩
  obtain ⟨ε,hε,near⟩ := inside
  have fixed := Endpoint.selectedCut_fixed_room_of_near ht cut keeps hε near fixedD
  exact Endpoint.reached (HE.endpoint.selectedCut ht cut keeps).endpoint _
    ⟨_, e, L, 1, widthQ, measured, own, shapes, roomL, recsL, fixed⟩

end Layout

#print axioms Layout.composite_members_across_stored

end Hilbert16.CleanRoom
