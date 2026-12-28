import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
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
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.BoundedPlainVisibleComposition
import Hilbert16.CleanRoom.Tools.CenterChartCases
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedReaders
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.CompletedChargeComposition
import Hilbert16.CleanRoom.Tools.ComposedCut
import Hilbert16.CleanRoom.Tools.ComposedHits
import Hilbert16.CleanRoom.Tools.ComposedLayout
import Hilbert16.CleanRoom.Tools.ComposedRecords
import Hilbert16.CleanRoom.Tools.ComposedRoom
import Hilbert16.CleanRoom.Tools.ComposedSlots
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.ExactReplayCut
import Hilbert16.CleanRoom.Tools.ExactReplayCutNear
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.LiteralSlots
import Hilbert16.CleanRoom.Tools.NearCutKeepsSlices
import Hilbert16.CleanRoom.Tools.PromotionCutProfile
import Hilbert16.CleanRoom.Tools.PromotionFinalRoom
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.ReplayedAdmission
import Hilbert16.CleanRoom.Tools.ResponseCutLayout
import Hilbert16.CleanRoom.Tools.ResponseOnCut
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.VisibleComposedSegment
import Hilbert16.CleanRoom.Tools.VisibleCompositionCore
/-! # A completed prefix followed by a visible chart is a visible chart

A visible chart of the end of a completed visible prefix starts either on that
end itself or on a closed start of it. In the first case the response is
appended to the prefix. In the second case the prefix is replayed change by
change on the matching closed start of its own start, the response follows, and
a selected product cut of the final chart makes the composed input map that of
the prefix after the response. In both cases the composed calculation is
visible: its square, records and room come from the two parts. The cofinality of
the solved rooms, the backgrounds of the paired stages and the monomial charges
of the replayed prefix are named and proved elsewhere.
Source: `05-elimination.tex:69–98,233–269,413–435,627–635,793–816,1022–1036`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The monomial charges of a completed prefix, replayed on a retest of its
start in front of a response, are moderate at the composed hits, given those of
the prefix and of the response. Source: `05-elimination.tex:69–83,118–131,233–269,793–816`. -/
def ComposedCharges (source : RootCertificate P A) : Prop :=
  ∀ {X I E J I' D : Endpoint source} (C : Segment X I E) (V : Segment X J I') (S : Segment E I' D)
    (q : Retention I J) {skip : ℕ} {t : ℕ → ℕ},
    S.retention.StageReceipts skip → (∀ i < skip, I'.instructions[i]? = some .select) →
    S.retention.sameInsertion q → q.RepeatedStart t → J.path.length = I.path.length + skip →
    V.retention = C.retention.compose q → V.clock = C.clock ∘ t →
    List.Forall₂ (LiftedReplay source (I'.n-E.n) q.free) C.changes V.changes →
    C.Hits → S.Hits → (V.extend S.suffix).Hits →
    (V.extend S.suffix).index = C.index ∘ S.index →
    (∀ᶠ a in atTop, q.project (V.atStart (S.atStart (D.anchors.point a))) =
      C.atStart (S.input (D.anchors.point a))) →
    ∀ ρ τ η : ℕ → ℝ, C.chargesAtHits ρ → S.chargesAtHits τ →
      (∀ a, C.hitScale ρ (S.index a) = (V.extend S.suffix).hitScale η a) →
      (∀ a, S.hitScale τ a = (V.extend S.suffix).hitScale η a) →
      (V.extend S.suffix).chargesAtHits η

/-- The monomial charges of a completed prefix, replayed on a closed start of
the start of a response, are moderate at the composed hits, given those of the
prefix and of the response. Source: `05-elimination.tex:69–83,118–131,233–269,793–816`. -/
def ComposedChargesAlong (source : RootCertificate P A) : Prop :=
  ∀ {X I E J I' D : Endpoint source} (C : Segment X I E) (V : Segment X J I') (S : Segment E I' D)
    (q : Retention I J) {σ t : ℕ → ℕ},
    S.retention.FrontStage S.clock → Retention.ClosedPairs S.retention S.clock true true E.path I'.path →
    S.retention.QuietStoresFree → S.retention.ReplayedAlong S.clock q C V σ → S.retention.sameInsertion q → q.Closed t →
    V.retention = C.retention.compose q → V.clock = C.clock ∘ t →
    C.Hits → S.Hits → (V.extend S.suffix).Hits →
    (V.extend S.suffix).index = C.index ∘ S.index →
    (∀ᶠ a in atTop, q.project (V.atStart (S.atStart (D.anchors.point a))) =
      C.atStart (S.input (D.anchors.point a))) →
    ∀ ρ τ η : ℕ → ℝ, C.chargesAtHits ρ → S.chargesAtHits τ →
      (∀ a, C.hitScale ρ (S.index a) = (V.extend S.suffix).hitScale η a) →
      (∀ a, S.hitScale τ a = (V.extend S.suffix).hitScale η a) →
      (V.extend S.suffix).chargesAtHits η

/-- A bounded background which a residual does not reach on an old stage is not
reached on the stage of the partner, in a prefix replayed on a closed start.
Source: `05-elimination.tex:100–118,233–269,295–332`. -/
def ReplayBackgroundsAlong (source : RootCertificate P A) : Prop :=
  ∀ {X I E J K : Endpoint source} (B : Segment X I E) (C : Segment X J K) (p : Retention E K)
    (s : ℕ → ℕ) (q : Retention I J) (σ : ℕ → ℕ), p.ReplayedAlong s q B C σ → p.sameInsertion q →
    C.retention = B.retention.compose q →
    (∀ i c, B.changes[i]? = some c → B.validChange i c) → p.StageBackgroundsAlong B C σ

variable {source : RootCertificate P A}

namespace Segment.ExactReplayCut

variable {X Y I I₀ J E : Endpoint source}
  {B : Segment X I₀ Y} {V : Segment X I J} {S : Segment Y J E} (R : ExactReplayCut B V S)

theorem extended_atStart : (S.extend R.tail).atStart = S.atStart := by
  funext x
  rw [Segment.extend_atStart]
  exact congrArg S.atStart (congrFun (E.readingSegment_maps R.strict R.cut R.points).1 x)

end Segment.ExactReplayCut

private theorem heq_apply_val' {a a' c c' : ℕ} (ha : a = a') (hc : c = c')
    {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'} (h : HEq f g) (y : Fin a) :
    (f y).val = (g (Fin.cast ha y)).val := by
  subst ha hc
  rw [eq_of_heq h]
  rfl

/-- The nodes and free inputs of a calculation started on the composite of the
start of a prefix and a retest are those of the prefix read through a response
whose start has the same insertion. -/
theorem composed_nodes_frees_of {X I E J I' D : Endpoint source}
    (C : Segment X I E) (S : Segment E I' D) (q : Retention I J) (insertion : S.retention.sameInsertion q)
    (W : Segment X J D) (ret : W.retention = C.retention.compose q) :
    (∀ i, W.oldNode i = S.oldNode (C.oldNode i)) ∧ ∀ j, W.oldFree j = S.oldFree (C.oldFree j) := by
  have hm : J.m = I'.m := by
    have := W.sameFlag
    have := S.sameFlag
    omega
  have hk : J.k = I'.k := by
    have := W.sameFree
    have := S.sameFree
    omega
  constructor
  · intro i
    apply Fin.ext
    unfold Segment.oldNode
    rw [ret]
    simp only [Fin.val_cast]
    exact heq_apply_val' C.sameFlag hm insertion.1 (C.retention.node i)
  · intro j
    apply Fin.ext
    unfold Segment.oldFree
    rw [ret]
    simp only [Fin.val_cast]
    exact heq_apply_val' C.sameFree hk insertion.2.1 (C.retention.free j)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The visible chart of a completed prefix followed by a visible response, from
the structural facts of the composed calculation and its charges.
Source: `05-elimination.tex:69–98,413–435,627–635,653–673,793–816`. -/
theorem visibleChart_of_composed_parts (calculus : Packages.FormulaPacketClosure source)
    {X I E I' D J : Endpoint source} (i : Fin (X.d+1))
    {C : Segment X I E} {r : ℕ} {L : Layout C 0 r} (ready : C.VisiblePrefix i L)
    {S : Segment E I' D} {r' : ℕ} (L' : Layout S 0 r') (lower : L'.Regular) {loss' pwS : ℕ}
    (jacS : L'.JacobianBound id L'.anchor
      (S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|)) loss')
    (roomS : RoomIn D.anchors.point
      (S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|)) pwS
      (frozenSlice S.oldFree D.anchors.point) D.field.core.realDomain)
    (keepsS : S.KeepsRoom (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|))
    (unitS : D.UnitAt (S.outputSlot (C.outputSlot i ready.regular.1.slots) lower.1.slots))
    (W : Segment X J D) (hitsW : W.Hits)
    (map : ∀ x ∈ D.field.core.realDomain, W.input x = C.input (S.input x))
    (clock : W.index = C.index ∘ S.index)
    (frees : ∀ j, W.oldFree j = S.oldFree (C.oldFree j))
    (names : (W.outputSlot i hitsW.slots).val =
      (S.outputSlot (C.outputSlot i ready.regular.1.slots) lower.1.slots).val)
    (valid : ∀ j c, W.changes[j]? = some c → W.validChange j c)
    (recipe : W.retention.Closed W.clock) (quiet : W.retention.NoQuietStores) (whole : W.noRestriction)
    (stores : W.StoresRecords) (count : W.retention.addedCount = W.promotionCount)
    (charges : W.chargesAtHits (fun a => min 1 |X.samples i (W.clock a)|))
    (positive : ∀ᶠ a in atTop, X.samples i a ≠ 0) (small : Tendsto (X.samples i) atTop (𝓝 0)) :
    VisibleChart X i := by
  have hitsC := ready.regular.1
  have hitsS := lower.1
  have widthC : ∀ a, C.hitScale (fun a => min 1 |X.samples i (C.clock a)|) (S.index a) =
      W.hitScale (fun a => min 1 |X.samples i (W.clock a)|) a := by
    intro a
    change min 1 |X.samples i (C.index (S.index a))| = min 1 |X.samples i (W.index a)|
    rw [clock]
    rfl
  have widthS : ∀ a,
      S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|) a =
        W.hitScale (fun a => min 1 |X.samples i (W.clock a)|) a := by
    intro a
    change min 1 |E.samples (C.outputSlot i hitsC.slots) (S.index a)| = min 1 |X.samples i (W.index a)|
    rw [InductionCases.Segment.samples_hit C hitsC i,clock]
    rfl
  have units : ∀ᶠ a in atTop, 0 < W.hitScale (fun a => min 1 |X.samples i (W.clock a)|) a ∧
      W.hitScale (fun a => min 1 |X.samples i (W.clock a)|) a ≤ 1 := by
    filter_upwards [hitsW.strict.tendsto_atTop.eventually positive] with a ha
    change 0 < min 1 |X.samples i (W.index a)| ∧ min 1 |X.samples i (W.index a)| ≤ 1
    exact ⟨lt_min one_pos (abs_pos.mpr ha),min_le_left _ _⟩
  have keepsW := composed_keepsRoom hitsS frees widthC widthS units ready.room keepsS
  have eqS : S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|) =
      W.hitScale (fun a => min 1 |X.samples i (W.clock a)|) := funext widthS
  rw [eqS] at roomS
  obtain ⟨pw,pwpos,roomW⟩ := terminal_room_of_keeps W hitsW roomS units keepsW
  exact visibleChart_of_composed calculus i ready L' lower jacS unitS W hitsW map clock frees names
    valid recipe quiet whole stores count charges pwpos roomW keepsW positive small

/-- A replay with quiet changes between keeps the number of structural changes. -/
theorem LiftedReplay.shape_length_of_paired {e M K M' K' : ℕ} {f : Fin K ↪o Fin K'}
    {cs : List (Change M K)} {ds : List (Change M' K')}
    (pairs : Retention.PairedPaths (LiftedReplay source e f) Change.Quiet cs ds) :
    (cs.filterMap Change.shape).length = (ds.filterMap Change.shape).length := by
  induction pairs with
  | nil => rfl
  | @pair c d cs ds head _ ih =>
    have iso := head.1.2.1
    cases hc : c.shape <;> cases hd : d.shape <;> rw [hc,hd] at iso <;>
      simp only [List.filterMap_cons,hc,hd,List.length_cons,ih] <;> simp at iso
  | @quiet d cs ds q _ ih =>
    simp only [List.filterMap_cons,Change.shape_of_quiet q,ih]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The completed visible prefix of a completed prefix followed by a completed
calculation, from the structural facts of the composed calculation and its charges,
when the scalar is nonzero and tends to zero along the composed hits.
Source: `05-elimination.tex:69–98,413–435,627–635,653–673,793–816`. -/
theorem visiblePrefix_of_composed_parts_along (calculus : Packages.FormulaPacketClosure source)
    {X I E I' D J : Endpoint source} (i : Fin (X.d+1))
    {C : Segment X I E} {r : ℕ} {L : Layout C 0 r} (ready : C.VisiblePrefix i L)
    {S : Segment E I' D} {r' : ℕ} (L' : Layout S 0 r') (lower : L'.Regular) {loss' pwS : ℕ}
    (jacS : L'.JacobianBound id L'.anchor
      (S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|)) loss')
    (roomS : RoomIn D.anchors.point
      (S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|)) pwS
      (frozenSlice S.oldFree D.anchors.point) D.field.core.realDomain)
    (keepsS : S.KeepsRoom (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|))
    (W : Segment X J D) (hitsW : W.Hits)
    (map : ∀ x ∈ D.field.core.realDomain, W.input x = C.input (S.input x))
    (clock : W.index = C.index ∘ S.index)
    (frees : ∀ j, W.oldFree j = S.oldFree (C.oldFree j))
    (valid : ∀ j c, W.changes[j]? = some c → W.validChange j c)
    (recipe : W.retention.Closed W.clock) (quiet : W.retention.NoQuietStores) (whole : W.noRestriction)
    (stores : W.StoresRecords) (count : W.retention.addedCount = W.promotionCount)
    (charges : W.chargesAtHits (fun a => min 1 |X.samples i (W.clock a)|))
    (positive : ∀ᶠ a in atTop, X.samples i (W.index a) ≠ 0)
    (small : Tendsto (fun a => X.samples i (W.index a)) atTop (𝓝 0)) :
    ∃ (r'' : ℕ) (M : Layout W 0 r''), W.VisiblePrefix i M := by
  have hitsC := ready.regular.1
  have hitsS := lower.1
  have widthC : ∀ a, C.hitScale (fun a => min 1 |X.samples i (C.clock a)|) (S.index a) =
      W.hitScale (fun a => min 1 |X.samples i (W.clock a)|) a := by
    intro a
    change min 1 |X.samples i (C.index (S.index a))| = min 1 |X.samples i (W.index a)|
    rw [clock]
    rfl
  have widthS : ∀ a,
      S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|) a =
        W.hitScale (fun a => min 1 |X.samples i (W.clock a)|) a := by
    intro a
    change min 1 |E.samples (C.outputSlot i hitsC.slots) (S.index a)| = min 1 |X.samples i (W.index a)|
    rw [InductionCases.Segment.samples_hit C hitsC i,clock]
    rfl
  have units : ∀ᶠ a in atTop, 0 < W.hitScale (fun a => min 1 |X.samples i (W.clock a)|) a ∧
      W.hitScale (fun a => min 1 |X.samples i (W.clock a)|) a ≤ 1 := by
    filter_upwards [positive] with a ha
    change 0 < min 1 |X.samples i (W.index a)| ∧ min 1 |X.samples i (W.index a)| ≤ 1
    exact ⟨lt_min one_pos (abs_pos.mpr ha),min_le_left _ _⟩
  have keepsW := composed_keepsRoom hitsS frees widthC widthS units ready.room keepsS
  have eqS : S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|) =
      W.hitScale (fun a => min 1 |X.samples i (W.clock a)|) := funext widthS
  rw [eqS] at roomS
  obtain ⟨pw,pwpos,roomW⟩ := terminal_room_of_keeps W hitsW roomS units keepsW
  exact visiblePrefix_of_composed_along calculus i ready L' lower jacS W hitsW map clock frees
    valid recipe quiet whole stores count charges pwpos roomW keepsW positive small

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The completed visible prefix of a completed prefix followed by a completed
calculation, from the structural facts of the composed calculation and its charges.
Source: `05-elimination.tex:69–98,413–435,627–635,653–673,793–816`. -/
theorem visiblePrefix_of_composed_parts (calculus : Packages.FormulaPacketClosure source)
    {X I E I' D J : Endpoint source} (i : Fin (X.d+1))
    {C : Segment X I E} {r : ℕ} {L : Layout C 0 r} (ready : C.VisiblePrefix i L)
    {S : Segment E I' D} {r' : ℕ} (L' : Layout S 0 r') (lower : L'.Regular) {loss' pwS : ℕ}
    (jacS : L'.JacobianBound id L'.anchor
      (S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|)) loss')
    (roomS : RoomIn D.anchors.point
      (S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|)) pwS
      (frozenSlice S.oldFree D.anchors.point) D.field.core.realDomain)
    (keepsS : S.KeepsRoom (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|))
    (W : Segment X J D) (hitsW : W.Hits)
    (map : ∀ x ∈ D.field.core.realDomain, W.input x = C.input (S.input x))
    (clock : W.index = C.index ∘ S.index)
    (frees : ∀ j, W.oldFree j = S.oldFree (C.oldFree j))
    (valid : ∀ j c, W.changes[j]? = some c → W.validChange j c)
    (recipe : W.retention.Closed W.clock) (quiet : W.retention.NoQuietStores) (whole : W.noRestriction)
    (stores : W.StoresRecords) (count : W.retention.addedCount = W.promotionCount)
    (charges : W.chargesAtHits (fun a => min 1 |X.samples i (W.clock a)|))
    (positive : ∀ᶠ a in atTop, X.samples i a ≠ 0) (small : Tendsto (X.samples i) atTop (𝓝 0)) :
    ∃ (r'' : ℕ) (M : Layout W 0 r''), W.VisiblePrefix i M :=
  visiblePrefix_of_composed_parts_along calculus i ready L' lower jacS roomS keepsS W hitsW map clock frees
    valid recipe quiet whole stores count charges (hitsW.strict.tendsto_atTop.eventually positive)
    (small.comp hitsW.strict.tendsto_atTop)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A visible response which starts on the end of the prefix itself is appended
to the prefix. Source: `05-elimination.tex:69–98,627–635,793–816,1022–1036`. -/
theorem visibleChart_of_plain_response (calculus : Packages.FormulaPacketClosure source)
    {X I E D : Endpoint source} (i : Fin (X.d+1)) {C : Segment X I E} {r : ℕ} {L : Layout C 0 r}
    (ready : C.VisiblePrefix i L) (active : 0 < C.shape.length)
    {S : Segment E E D} (plain : S.Plain) {r' : ℕ} {L' : Layout S 0 r'}
    (resp : S.VisibleResponse (C.outputSlot i ready.regular.1.slots) L')
    (positive : ∀ᶠ a in atTop, X.samples i a ≠ 0) (small : Tendsto (X.samples i) atTop (𝓝 0)) :
    VisibleChart X i := by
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
  exact visibleChart_of_composed_parts calculus i ready L' resp.regular jacS roomS resp.room
    resp.unit W hitsW map clock frees names valid recipe ready.quiet whole stores count charges positive small

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A completed calculation which starts on a closed start of the end of the
prefix: the prefix is replayed on the matching closed start of its start, the
calculation follows, and a selected product cut of the final chart makes the
composed input map that of the prefix after the calculation. A property of the
final output slot which survives selected cuts passes to the composite.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:69–98,233–269,413–435,793–816,1022–1036`. -/
theorem composedPrefix_of_retested_response (calculus : Packages.FormulaPacketClosure source)
    (solved : SolvedRoomCofinal source) (backgrounds : ReplayBackgroundsAlong source)
    (charges : ComposedChargesAlong source)
    {X I E I' E' : Endpoint source} (i : Fin (X.d+1)) {C : Segment X I E} {r : ℕ} {L : Layout C 0 r}
    (ready : C.VisiblePrefix i L) (active : 0 < C.shape.length)
    {S : Segment E I' E'} {r' : ℕ} {L' : Layout S 0 r'}
    (resp : S.VisiblePrefix (C.outputSlot i ready.regular.1.slots) L')
    (here : S.retention.FrontStage S.clock)
    (closedPairs : Retention.ClosedPairs S.retention S.clock true true E.path I'.path)
    (positive : ∀ᶠ a in atTop, X.samples i a ≠ 0) (small : Tendsto (X.samples i) atTop (𝓝 0))
    (Pr : ∀ D : Endpoint source, Fin (D.d+1) → Prop)
    (transfer : ∀ {D : Endpoint source} {s : ℕ → ℕ} (hs : StrictMono s) {U : Set (Space D.n)}
      {V : Set (Space D.k)} (cut : Stage.cuttable D.slots U V)
      (points : ∀ a, D.anchors.point (s a) ∈ productSet U V) (j : Fin (D.d+1)),
      Pr D j → Pr (D.selectedCut hs cut points).endpoint j)
    (atEnd : Pr E' (S.outputSlot (C.outputSlot i ready.regular.1.slots) resp.regular.1.slots)) :
    ∃ (J D : Endpoint source) (W : Segment X J D) (r'' : ℕ) (M : Layout W 0 r'') (pre : W.VisiblePrefix i M),
      0 < W.shape.length ∧ Pr D (W.outputSlot i pre.regular.1.slots) ∧
        (E'.history.chain.cutsKeepSlices → D.history.chain.cutsKeepSlices) := by
  have hitsC := ready.regular.1
  have hitsS := resp.regular.1
  have validC := ready.regular.2.2.1
  have pass : S.retention.Passive := here.2.1
  have quietFree := resp.quiet.quietStoresFree
  obtain ⟨J,later,q,t,qclosed,_,insertion,slots,tclock,maps,qquiet,replay⟩ :=
    Retention.Closed.replayed_blocks here closedPairs C
  have compStart : (C.retention.compose q).Closed (C.clock ∘ t) :=
    Retention.Closed.compose_closed solved ready.recipe qclosed
  obtain ⟨V,ret,vclock,_,σ,rep⟩ := replay compStart.starts
  have wholePairs := rep.2.2.2.1 C.changes.length le_rfl
  rw [List.take_length, rep.2.1, List.take_length] at wholePairs
  have validV := rep.admission insertion ret validC calculus
    (backgrounds C V S.retention S.clock q σ rep insertion ret validC)
  have along : ∀ W : PacketRegimeWitness E'.field.core, ∀ᶠ a in atTop,
      S.retention.FreeAdmitted (I'.inputAt E' S.earlier (W.point a)) →
        q.project (J.inputAt I' later (I'.inputAt E' S.earlier (W.point a))) =
          I.inputAt E C.earlier (S.retention.project (I'.inputAt E' S.earlier (W.point a))) := by
    intro W
    filter_upwards [maps.on_earlier S.earlier W] with a h adm
    exact (h adm).self_of_nhds
  have mapR : ∀ W : PacketRegimeWitness E'.field.core, ∀ᶠ a in atTop,
      V.input (S.atStart (W.point a)) = C.input (S.input (W.point a)) := by
    intro W
    filter_upwards [along W] with a cmp
    have free : S.retention.FreeAdmitted (I'.inputAt E' S.earlier (W.point a)) :=
      ((E.field.core.real_domain_product _).mp (hitsS.inside (W.admissible a))).2
    change V.retention.project (J.inputAt I' later (I'.inputAt E' S.earlier (W.point a))) =
      C.retention.project (I.inputAt E C.earlier (S.retention.project (I'.inputAt E' S.earlier (W.point a))))
    rw [ret,Retention.compose_project,Function.comp_apply,cmp free]
  have clockR : ∀ᶠ a in atTop, (V.extend S.suffix).index a = (C.index ∘ S.index) a := by
    obtain ⟨N,late⟩ := eventually_atTop.mp tclock
    filter_upwards [eventually_ge_atTop N] with a ha
    simp only [Segment.extend_index,Function.comp_apply]
    change V.clock (J.indexAt I' later (I'.indexAt E' S.earlier a)) =
      C.clock (I.indexAt E C.earlier (S.clock (I'.indexAt E' S.earlier a)))
    rw [vclock,Function.comp_apply]
    congr 1
    apply late
    exact le_trans ha ((Endpoint.indexAt_strictMono S.earlier).id_le a)
  obtain ⟨R,ε,hε,near⟩ := Segment.cofinal_replay_cut_near C V S mapR clockR
  -- the response on the cut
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
  obtain ⟨L'',ok'',stores'',_,jac'',room''⟩ :=
    R.layout_room_added L' resp.regular resp.stores _ _ _ ε hε near unitsS roomS jacS
  have scaleCut := R.extended_hitScale
    (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|)
  rw [← scaleCut] at jac'' room''
  have unitsS' : ∀ᶠ a in atTop,
      0 < (S.extend R.tail).hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|) a ∧
      (S.extend R.tail).hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|) a ≤ 1 := by
    rw [scaleCut]
    exact R.strict.tendsto_atTop.eventually unitsS
  have keeps'' := R.extended_keepsRoom resp.room hε near unitsS'
  have atEnd'' : Pr R.D ((S.extend R.tail).outputSlot (C.outputSlot i hitsC.slots) ok''.1.slots) := by
    have moved := transfer R.strict R.cut R.points _ atEnd
    have le : E'.d ≤ R.D.d := R.tail.earlier.d_le
    have eq : (S.extend R.tail).outputSlot (C.outputSlot i hitsC.slots) ok''.1.slots =
        S.outputSlot (C.outputSlot i hitsC.slots) resp.regular.1.slots :=
      Fin.ext ((congrArg Fin.val (Segment.extend_outputSlot_of_plain S R.tail R.plain
        (C.outputSlot i hitsC.slots) resp.regular.1.slots le ok''.1.slots)).trans
        (R.plain.outputSlot_val (S.outputSlot (C.outputSlot i hitsC.slots) resp.regular.1.slots) le))
    rw [eq]
    exact moved
  -- the composed calculation
  have hitsS' : (S.extend R.tail).Hits := ok''.1
  obtain ⟨nodes,frees⟩ := composed_nodes_frees_of C (S.extend R.tail) q insertion
    (V.extend (S.extend R.tail).suffix) ret
  have names : ∀ (j : Fin (X.d+1)) (h : X.d ≤ R.D.d),
      ((V.extend (S.extend R.tail).suffix).outputSlot j h).val =
        ((S.extend R.tail).outputSlot (C.outputSlot j hitsC.slots) hitsS'.slots).val :=
    fun j h => Retention.SlotsAlong.composed_outputSlot_val C V (S.extend R.tail) q ret slots j h
      hitsC.slots hitsS'.slots
  have map : ∀ x ∈ R.D.field.core.realDomain,
      (V.extend (S.extend R.tail).suffix).input x = C.input ((S.extend R.tail).input x) := by
    intro x hx
    rw [Segment.extend_input]
    exact R.input_eq x hx
  have clock : (V.extend (S.extend R.tail).suffix).index = C.index ∘ (S.extend R.tail).index := R.clock_eq
  have hitsW : (V.extend (S.extend R.tail).suffix).Hits :=
    Segment.Hits.of_composed C hitsC (S.extend R.tail) hitsS' _ map clock nodes frees names
  have validW := replayed_extend_valid_paired C V (S.extend R.tail) q pass insertion ret wholePairs active
    validV ok''.2.2.1
  have recipeW : (V.extend (S.extend R.tail).suffix).retention.Closed
      (V.extend (S.extend R.tail).suffix).clock := by
    change V.retention.Closed V.clock
    rw [ret,vclock]
    exact compStart
  have quietW : (V.extend (S.extend R.tail).suffix).retention.NoQuietStores := by
    change V.retention.NoQuietStores
    rw [ret]
    exact ready.quiet.compose (qquiet resp.quiet) qclosed
  have wholeW : (V.extend (S.extend R.tail).suffix).noRestriction := by
    apply Segment.extend_no_restriction
    · exact Change.noRestriction_of_paired wholePairs ready.regular.2.1
    · exact ok''.2.1
  have storesW := composed_storesRecords_along C V (S.extend R.tail) q rep pass insertion ret
    ready.stores stores''
  have countW : (V.extend (S.extend R.tail).suffix).retention.addedCount =
      (V.extend (S.extend R.tail).suffix).promotionCount := by
    have h₁ := L.addedCount_eq
    have h₂ := L'.addedCount_eq
    have h₃ := Retention.addedCount_size q
    have h₄ := Retention.addedCount_size S.retention
    have h₅ := Retention.addedCount_compose C.retention q
    have h₆ := ready.regular.count
    have h₇ := ok''.count
    have h₈ := Segment.extend_promotion_count V (S.extend R.tail).suffix
    have h₉ := Segment.promotionCount_of_paired C V wholePairs
    have h₁₀ := insertion.2.2.2
    have leJ : I.n ≤ J.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
    have leK : E.n ≤ I'.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding S.retention.ordinary
    have fk₁ := C.sameFree
    have fk₂ := V.sameFree
    have same : (S.extend R.tail).suffix.promotionCount = (S.extend R.tail).promotionCount := rfl
    change V.retention.addedCount = (V.extend (S.extend R.tail).suffix).promotionCount
    rw [ret]
    omega
  -- the charges of the composed calculation
  have posC : ∀ᶠ a in atTop, 0 ≤ C.hitScale (fun a => min 1 |X.samples i (C.clock a)|) a :=
    Eventually.of_forall fun a => le_min zero_le_one (abs_nonneg _)
  have posS : ∀ᶠ a in atTop,
      0 ≤ S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|) a :=
    Eventually.of_forall fun a => le_min zero_le_one (abs_nonneg _)
  have chargesC := controlP.chargesAtHits posC
  have chargesS' := Segment.charges_after_reading_cut S R.strict R.cut R.points _ (controlS.chargesAtHits posS)
  have atStartEq : ∀ᶠ a in atTop,
      q.project (V.atStart ((S.extend R.tail).atStart (R.D.anchors.point a))) =
        C.atStart ((S.extend R.tail).input (R.D.anchors.point a)) := by
    filter_upwards [R.strict.tendsto_atTop.eventually (along E'.anchors)] with a cmp
    have free : S.retention.FreeAdmitted (I'.inputAt E' S.earlier (E'.anchors.point (R.selector a))) :=
      ((E.field.core.real_domain_product _).mp (hitsS.inside (E'.anchors.admissible _))).2
    rw [R.extended_input,R.extended_atStart]
    exact cmp free
  have widthC : ∀ a, C.hitScale (fun a => min 1 |X.samples i (C.clock a)|) ((S.extend R.tail).index a) =
      (V.extend (S.extend R.tail).suffix).hitScale
        (fun a => min 1 |X.samples i ((V.extend (S.extend R.tail).suffix).clock a)|) a := by
    intro a
    change min 1 |X.samples i (C.index ((S.extend R.tail).index a))| =
      min 1 |X.samples i ((V.extend (S.extend R.tail).suffix).index a)|
    rw [clock]
    rfl
  have widthS : ∀ a,
      (S.extend R.tail).hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|) a =
        (V.extend (S.extend R.tail).suffix).hitScale
          (fun a => min 1 |X.samples i ((V.extend (S.extend R.tail).suffix).clock a)|) a := by
    intro a
    change min 1 |E.samples (C.outputSlot i hitsC.slots) ((S.extend R.tail).index a)| =
      min 1 |X.samples i ((V.extend (S.extend R.tail).suffix).index a)|
    rw [InductionCases.Segment.samples_hit C hitsC i,clock]
    rfl
  have chargesW := charges C V (S.extend R.tail) q here closedPairs quietFree rep insertion qclosed ret vclock
    hitsC hitsS' hitsW clock atStartEq _ _ _ chargesC chargesS' widthC widthS
  obtain ⟨r'',M',pre⟩ := visiblePrefix_of_composed_parts calculus i ready L'' ok'' jac'' room'' keeps''
    _ hitsW map clock frees validW recipeW quietW wholeW storesW countW chargesW positive small
  have activeW : 0 < (V.extend (S.extend R.tail).suffix).shape.length := by
    have h₁ : C.shape.length = V.shape.length := LiftedReplay.shape_length_of_paired wholePairs
    have h₂ := Segment.extend_shape_length V (S.extend R.tail).suffix
    omega
  refine ⟨J,R.D,_,r'',M',pre,activeW,?_,
    E'.selectedCut_keepsSlices_of_near R.strict R.cut R.points hε near⟩
  have same : (V.extend (S.extend R.tail).suffix).outputSlot i pre.regular.1.slots =
      (S.extend R.tail).outputSlot (C.outputSlot i hitsC.slots) ok''.1.slots := Fin.ext (names i _)
  rw [same]
  exact atEnd''

/-- A visible response which starts on a closed start of the end of the prefix
gives the visible chart of the composed calculation.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:69–98,233–269,413–435,793–816,1022–1036`. -/
theorem visibleChart_of_retested_response (calculus : Packages.FormulaPacketClosure source)
    (solved : SolvedRoomCofinal source) (backgrounds : ReplayBackgroundsAlong source)
    (charges : ComposedChargesAlong source)
    {X I E I' E' : Endpoint source} (i : Fin (X.d+1)) {C : Segment X I E} {r : ℕ} {L : Layout C 0 r}
    (ready : C.VisiblePrefix i L) (active : 0 < C.shape.length)
    {S : Segment E I' E'} {r' : ℕ} {L' : Layout S 0 r'}
    (resp : S.VisibleResponse (C.outputSlot i ready.regular.1.slots) L')
    (here : S.retention.FrontStage S.clock)
    (closedPairs : Retention.ClosedPairs S.retention S.clock true true E.path I'.path)
    (positive : ∀ᶠ a in atTop, X.samples i a ≠ 0) (small : Tendsto (X.samples i) atTop (𝓝 0)) :
    VisibleChart X i := by
  obtain ⟨J,D,W,r'',M,pre,_,unit,_⟩ := composedPrefix_of_retested_response calculus solved backgrounds charges
    i ready active resp.toVisiblePrefix here closedPairs positive small (fun D j => D.UnitAt j)
    (fun {D} {_} hs {_} {_} cut points j u => D.selectedCut_unit calculus hs cut points j u) resp.unit
  exact J.reached _ (D.reached _ ⟨W,r'',M,{ toVisiblePrefix := pre, unit := unit }⟩)

/-- A completed prefix followed by a visible chart is a visible chart, given the
cofinality of the solved rooms, the backgrounds of the paired stages and the
charges of the replayed prefix.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:69–98,233–261,413–435,793–816,1022–1036`. -/
theorem visibleChartComposition {origin : RootCertificate P A}
    (solved : SolvedRoomCofinal origin.prepared) (backgrounds : ReplayBackgroundsAlong origin.prepared)
    (charges : ComposedChargesAlong origin.prepared) :
    InductionCases.VisibleChartComposition origin := by
  intro given X I E i r C L ready active positive small response
  have calculus := given.1
  apply Reached.elim response
  intro I' hI'
  apply Reached.elim hI'
  rintro E' ⟨S,r',L',resp⟩
  rcases resp.recipe.unchanged_or_stage with ⟨same,hp,hs⟩ | ⟨here,closedPairs⟩
  · subst same
    exact visibleChart_of_plain_response calculus i ready active ⟨eq_of_heq hp,hs⟩ resp positive small
  · exact visibleChart_of_retested_response calculus solved backgrounds charges i ready active resp
      here closedPairs positive small

#print axioms Segment.ExactReplayCut.extended_atStart
#print axioms composed_nodes_frees_of
#print axioms visibleChart_of_composed_parts
#print axioms LiftedReplay.shape_length_of_paired
#print axioms visiblePrefix_of_composed_parts_along
#print axioms visiblePrefix_of_composed_parts
#print axioms composedPrefix_of_retested_response
#print axioms visibleChart_of_plain_response
#print axioms visibleChart_of_retested_response
#print axioms visibleChartComposition

end Hilbert16.CleanRoom
