import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.BoundaryLists
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AcrossAlongCut
import Hilbert16.CleanRoom.Tools.ActualWidthComparison
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.BoundedCompositeLayoutMaps
import Hilbert16.CleanRoom.Tools.BoundedCompositeOwnError
import Hilbert16.CleanRoom.Tools.BoundsJacobian
import Hilbert16.CleanRoom.Tools.CompletedRecordError
import Hilbert16.CleanRoom.Tools.CompositeExogenousKept
import Hilbert16.CleanRoom.Tools.CompositeJacobianAssembly
import Hilbert16.CleanRoom.Tools.CompositeLayout
import Hilbert16.CleanRoom.Tools.CompositeMemberClauses
import Hilbert16.CleanRoom.Tools.CompositeMemberControl
import Hilbert16.CleanRoom.Tools.CompositeMemberCounts
import Hilbert16.CleanRoom.Tools.CompositeMemberShapes
import Hilbert16.CleanRoom.Tools.CompositeMemberValid
import Hilbert16.CleanRoom.Tools.CompositeProfile
import Hilbert16.CleanRoom.Tools.CompositeRecordSplit
import Hilbert16.CleanRoom.Tools.CutBoundaryReads
import Hilbert16.CleanRoom.Tools.CutGenerators
import Hilbert16.CleanRoom.Tools.CutSmallerMember
import Hilbert16.CleanRoom.Tools.LateAddedAlong
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.MeasuredMemberCut
import Hilbert16.CleanRoom.Tools.MeasuredMemberCutParts
import Hilbert16.CleanRoom.Tools.MeasuredMemberPrepend
import Hilbert16.CleanRoom.Tools.MeasuredPrecision
import Hilbert16.CleanRoom.Tools.PlainTerminalProfile
import Hilbert16.CleanRoom.Tools.ReadingCutOwnError
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.SelectedProfileAgreement
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StoredRecordReads
import Hilbert16.CleanRoom.Tools.TraceAnyLift
import Hilbert16.CleanRoom.UniformPrefixPowers
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.PrefixSupport
/-! # A measured member of the composed family

A member of the smaller family at the end of the replay, cut to a selected
product at its end, gives a measured member of the composed family: the replay
followed by the cut member. Its layout is read through the bijection of the
fixed prefix and the lift with the exogenous block inserted; it is regular and
controlled by the fixed profile of the composed family; its exogenous anchors
are kept; its records have the accuracy of the smaller member, both at its own
anchors and at the references of the composed block; and its leading shapes
extend those of the composed block. The width of the smaller family along the
member is the width of the realization along the composed clock, so the
Jacobian bound and the clauses across the added free scales of the smaller
member hold in the scale of the composed member, and so do those of the
composed member.
Source: `05-elimination.tex:84–98,233–245,334–381,403–435,598–605,636–673,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem isPromotion_cast' {m k m' k' : ℕ} (hm : m = m') (hk : k = k') (c : Change m k) :
    (Change.cast hm hk c).isPromotion = c.isPromotion := by
  subst hm
  subst hk
  rfl

private theorem filter_map_cast_length' {m k m' k' : ℕ} (hm : m = m') (hk : k = k') (cs : List (Change m k)) :
    ((cs.map (Change.cast hm hk)).filter Change.isPromotion).length = (cs.filter Change.isPromotion).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, isPromotion_cast']
    split <;> simp [ih]

/-- The promotions of a calculation followed by a segment from its end are
those of the calculation and those of the segment. -/
theorem Segment.extend_suffix_promotions {X J₁ K D₀ E : Endpoint source} (G : Segment X J₁ K)
    (S : Segment D₀ K E) :
    ((G.extend S.suffix).changes.filter Change.isPromotion).length =
      (G.changes.filter Change.isPromotion).length + (S.changes.filter Change.isPromotion).length := by
  rw [Segment.extend_changes, List.filter_append, List.length_append]
  congr 1
  exact filter_map_cast_length' _ _ S.changes

namespace Layout

/-- The inverse records across the added free scales hold at any lower accuracy
in a unit scale. -/
theorem RecordsAcrossAdded.weaken_precision {X I E : Endpoint source} {C : Segment X I E} {e r : ℕ}
    {L : Layout C e r} {ρ : ℕ → ℝ} {π precision accuracy : ℕ} (h : L.RecordsAcrossAdded ρ π precision)
    (unit : ∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) (le : accuracy ≤ precision) :
    L.RecordsAcrossAdded ρ π accuracy := by
  obtain ⟨c, K, hc, hK, ev⟩ := h
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [ev, unit] with a ha hu g g₁ g₂ z hz hdom hinv
  exact (ha g g₁ g₂ z hz hdom hinv).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1 hu.2 le) hK.le)

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The replay followed by a member of the smaller family cut to a selected
product at its end is a measured member of the composed family, with the
accuracy of its own records, and its leading shapes extend those of the
composed block. -/
theorem composite_member_measured (calculus : Packages.FormulaPacketClosure source)
    {X W' U D X' J I' V' J₁ K E : Endpoint source}
    -- the fixed prefix and the lift
    (C : Segment X X W') (plain : C.Plain) (hitsC : C.Hits) (dim : W'.n = X.n)
    (plainC : C.retention = Retention.identity X)
    (VV : Segment W' U D) (hitsV : VV.Hits) {q : ℕ} (Mℓ : Layout VV 0 q) {ρV : ℕ → ℝ} {ℓ : ℕ}
    (jacC : (C.plain_layout plain dim).JacobianBound id (C.plain_layout plain dim).anchor (fun _ => 1) 0)
    (jacM : Mℓ.JacobianBound id Mℓ.anchor ρV ℓ)
    {q₁ : Retention X X'} (R₁ : Segment X X' U) (ret₁ : R₁.retention = C.retention.compose q₁)
    (ins₁ : VV.retention.sameInsertion q₁)
    -- the replayed continuation and the smaller block
    {q₂ : Retention X' J} (R₂ : Segment X J I') (B : Segment D I' V')
    (ret₂ : R₂.retention = (R₁.extend VV.suffix).retention.compose q₂)
    (ins₂ : B.retention.sameInsertion q₂)
    (passive₂ : q₂.Passive) (passiveB : B.retention.Passive) (cnt₂ : J.n - X'.n = I'.n - D.n)
    (hk : J.k = I'.k) (freshEq : q₂.freshFree = B.retention.freshFree)
    (inputs₂ : J.KeepsFirstInputs I' R₂.earlier (J.n - X'.n))
    (mapsB : B.retention.AlongFree fun z => q₂.project (J.inputAt I' R₂.earlier z) =
      X'.inputAt D (R₁.extend VV.suffix).earlier (B.retention.project z))
    -- the references of the composed and of the smaller block
    {r r' : ℕ} (refs : Fin r ↪ Fin (J.n + J.k))
    (hrefs : ∀ j, j ∈ range refs ↔ j ∉ range R₂.retention.position)
    {refsD : Fin r' ↪ Fin (I'.n + I'.k)} (refsB : ∀ c, c ∈ range refsD ↔ c ∉ range B.retention.position)
    -- the replay at the realization
    {p : Retention J J₁} {out : Retention I' K} (same : out.sameInsertion p) (passOut : out.Passive)
    (G : Segment X J₁ K) (retG : G.retention = R₂.retention.compose p)
    (keeps : ∀ c ∈ G.changes, c.KeepsAdded (J₁.n - J.n) p.free)
    (countG : r = (G.changes.filter Change.isPromotion).length + r')
    (fullG : ∀ {Z : Endpoint source} (S : Segment D K Z), S.noRestriction → (G.extend S.suffix).noRestriction)
    (validQG : ∀ {Z : Endpoint source} (S : Segment D K Z),
      (∀ y, S.retention.position y = out.position (B.retention.position y)) →
      (∀ j c, S.changes[j]? = some c → S.validChange j c) →
      ∀ j c, (G.extend S.suffix).changes[j]? = some c → (G.extend S.suffix).validChange j c)
    (readsG : ∀ {Z : Endpoint source} (S : Segment D K Z),
      (∀ z, S.retention.ordinary z = out.ordinary (B.retention.ordinary z)) → S.BoundaryReads →
      (G.extend S.suffix).BoundaryReads)
    (shapesG : List.Forall₂ (Shape.extended p.node p.free) R₂.shape G.shape)
    (mapsA : out.AlongFree fun z =>
      p.project (J₁.inputAt K G.earlier z) = J.inputAt I' R₂.earlier (out.project z))
    (matchOut : out.MatchesAlongFree) (through : B.retention.AdmitsThrough out)
    {w' : ℕ → ℕ} (addedOut : out.KeepsAddedAt J₁ w') (time : J₁.indexAt K G.earlier = w')
    (anchors : ∀ᶠ a in atTop, J₁.inputAt K G.earlier (K.anchors.point a) = J₁.anchors.point (w' a))
    (passFront : ∀ (x : Space (K.n + K.k)) (l : Fin J₁.n) (l' : Fin K.n), l'.val = l.val →
      l.val < J₁.n - J.n → J₁.inputAt K G.earlier x (Fin.castAdd J₁.k l) = x (Fin.castAdd K.k l'))
    (names : ∀ j : Fin (J.d+1),
      (out.slot (Fin.castLE (Nat.succ_le_succ R₂.earlier.d_le) j)).val = (p.slot j).val)
    -- the widths
    {w : StageWidth J₁} (reg : w.Regular J₁) {u : StageWidth K} (regU : u.Regular K)
    (expo : ∃ hm : K.m = J₁.m, ∀ i, u.exponent i = w.exponent (Fin.cast hm i))
    (eqU : EqOn (u.current K) (w.current J₁ ∘ J₁.inputAt K G.earlier) K.field.core.realDomain)
    (charges : G.chargesAtHits (w.current J₁ ∘ J₁.anchors.point))
    {pw : ℕ} (power : 1 ≤ pw)
    (room : RoomIn J₁.anchors.point (w.current J₁ ∘ J₁.anchors.point) pw
      (frozenSlice G.retention.free J₁.anchors.point) J₁.field.core.realDomain)
    -- the clock of the member along the composed block
    {s : ℕ → ℕ} (clockG : G.clock = R₂.clock ∘ s)
    (aligned : ∀ v : ℕ → ℕ, s = J.indexAt V' (R₂.extend B.suffix).earlier ∘ v →
      J.AnchorsKeptAlong V' (R₂.extend B.suffix).earlier v)
    (start : p.Starts s)
    (initial : ∃ v : ℕ → ℕ, StrictMono v ∧ s = J.indexAt V' (R₂.extend B.suffix).earlier ∘ v)
    -- the member of the smaller family
    {H : PrefixData K} {iD : Fin (D.d+1)} {planD : List (PendingStep I'.m I'.k)} {sD : ℕ → ℕ}
    {M orderD precision : ℕ} {C' : Segment D K E} {e : ℕ} {L' : Layout C' e r'} {st : ℕ}
    (hD : MeasuredMember iD B planD refsD out sD u M orderD precision H C' L' st)
    (ownD : L'.RecordError (C'.hitScale (u.current K ∘ K.anchors.point))
      (fun a j => K.anchors.point (K.indexAt E C'.earlier a) (L'.records j)) precision)
    {π : ℕ} (roomD : L'.RoomAcrossAdded (C'.hitScale (u.current K ∘ K.anchors.point)) π)
    (recordsAcrossD : L'.RecordsAcrossAdded (C'.hitScale (u.current K ∘ K.anchors.point)) π precision)
    (shapesD : List.Forall₂ (Shape.extended out.node out.free) B.shape
      ((C'.changes.take B.changes.length).filterMap Change.shape))
    (proj : ∀ z : Space (K.n + K.k), C'.retention.project z = (B.retention.compose out).project z)
    (large : pw < precision) {accuracy : ℕ} (enough : accuracy ≤ precision)
    -- the cut of the smaller member
    {t : ℕ → ℕ} (ht : StrictMono t) {Uc : Set (Space E.n)} {Wc : Set (Space E.k)}
    (cut : Stage.cuttable E.slots Uc Wc) (points : ∀ a, E.anchors.point (t a) ∈ productSet Uc Wc)
    (hitsQ : (G.extend (C'.extend (E.readingSegment ht cut points)).suffix).Hits)
    (readsCS : ∀ x ∈ (E.selectedCut ht cut points).endpoint.field.core.realDomain,
      Retention.CompositeReads q₂ B.retention p out R₂.earlier (R₁.extend VV.suffix).earlier G.earlier
        ((C'.extend (E.readingSegment ht cut points)).atStart x))
    (mapQ : ∀ x ∈ (E.selectedCut ht cut points).endpoint.field.core.realDomain,
      (G.extend (C'.extend (E.readingSegment ht cut points)).suffix).input x =
        C.input (VV.input ((C'.extend (E.readingSegment ht cut points)).input x)))
    (clockQ : (G.extend (C'.extend (E.readingSegment ht cut points)).suffix).index =
      (C.index ∘ VV.index) ∘ (C'.extend (E.readingSegment ht cut points)).index)
    (inside : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
      dist x (E.anchors.point (t a)) < ε → x ∈ productSet Uc Wc)
    -- the scale of the lift against the composed width
    {cS : ℝ} (hcS : 0 < cS) {sS : ℕ}
    (scale : ∀ᶠ a in atTop,
      0 < (G.extend (C'.extend (E.readingSegment ht cut points)).suffix).hitScale
        (w.current J₁ ∘ J₁.anchors.point) a ∧
      cS * (G.extend (C'.extend (E.readingSegment ht cut points)).suffix).hitScale
        (w.current J₁ ∘ J₁.anchors.point) a ^ sS ≤ ρV ((C'.extend (E.readingSegment ht cut points)).index a))
    {i : Fin (X.d+1)}
    (output : ∀ (h₁ : (G.extend (C'.extend (E.readingSegment ht cut points)).suffix).Hits)
      (h₂ : (C'.extend (E.readingSegment ht cut points)).Hits),
      (G.extend (C'.extend (E.readingSegment ht cut points)).suffix).outputSlot i h₁.slots =
        (C'.extend (E.readingSegment ht cut points)).outputSlot iD h₂.slots)
    -- the fixed profile of the composed family
    (order loss : ℕ) (one : 1 ≤ order)
    (lossEq : loss = sS * ℓ + (H.powers H.shape.length).inverseJacobian + 0)
    (nonempty : 0 < (G.compositeProfile H (List.ofFn fun j => p.position (refs j))).shape.length)
    {powers : Powers}
    (family : ∀ {Z' : Endpoint source} (S' : Segment K K Z') {e' r'' : ℕ}
      (M : Layout (G.extend S') e' r'') (ρ' : ℕ → ℝ) (precision : ℕ),
      (G.extend S').Hits →
      Tendsto ((G.extend S').hitScale ρ') atTop (𝓝 0) →
      (∀ᶠ i in atTop, 0 < (G.extend S').hitScale ρ' i ∧ (G.extend S').hitScale ρ' i ≤ 1) →
      H.agrees S' → (G.extend S').noRestriction →
      (G.extend S').GeneratorsAt Z' ρ' (G.compositeProfile H (List.ofFn fun j => p.position (refs j))) →
      List.ofFn M.records = List.ofFn (fun j => p.position (refs j)) →
      List.ofFn M.exogenous = placeOrder (H.exogenousOrder H.shape.length) →
      (G.extend S').BoundaryReads →
      M.JacobianBound id M.anchor ((G.extend S').hitScale ρ') loss →
      (∀ i c, (G.extend S').changes[i]? = some c → (G.extend S').validChange i c) →
      M.RoomAcrossAdded ((G.extend S').hitScale ρ') π →
      M.RecordsAcrossAdded ((G.extend S').hitScale ρ') π precision →
      M.Controlled (((G.compositeProfile H (List.ofFn fun j => p.position (refs j))).ordered
        G.retention).withPowers powers) ρ' order (some precision)) :
    ∃ L : Layout (G.extend (C'.extend (E.readingSegment ht cut points)).suffix) e r,
      MeasuredMember i (R₂.extend B.suffix)
        (planD.map (cast (congrArg₂ PendingStep R₂.sameFlag.symm R₂.sameFree.symm)))
        refs p s w M order accuracy
        (((G.compositeProfile H (List.ofFn fun j => p.position (refs j))).ordered G.retention).withPowers powers)
        (G.extend (C'.extend (E.readingSegment ht cut points)).suffix) L (G.changes.length + st) ∧
      L.RecordError ((G.extend (C'.extend (E.readingSegment ht cut points)).suffix).hitScale
          (w.current J₁ ∘ J₁.anchors.point))
        (fun a j => J₁.anchors.point (J₁.indexAt (E.selectedCut ht cut points).endpoint
          (G.extend (C'.extend (E.readingSegment ht cut points)).suffix).earlier a) (L.records j)) accuracy ∧
      List.Forall₂ (Shape.extended p.node p.free) (R₂.extend B.suffix).shape
        (((G.extend (C'.extend (E.readingSegment ht cut points)).suffix).changes.take
          (G.changes.length + B.changes.length)).filterMap Change.shape) ∧
      L.RoomAcrossAdded ((G.extend (C'.extend (E.readingSegment ht cut points)).suffix).hitScale
        (w.current J₁ ∘ J₁.anchors.point)) π ∧
      L.RecordsAcrossAdded ((G.extend (C'.extend (E.readingSegment ht cut points)).suffix).hitScale
        (w.current J₁ ∘ J₁.anchors.point)) π accuracy := by
  let S := C'.extend (E.readingSegment ht cut points)
  let Z := (E.selectedCut ht cut points).endpoint
  let L'c := L'.readingCut calculus ht cut points
  let Q := G.extend S.suffix
  let wρ := w.current J₁ ∘ J₁.anchors.point
  let uρ := u.current K ∘ K.anchors.point
  let recs := List.ofFn fun j => p.position (refs j)
  -- the smaller member on its cut
  obtain ⟨okS, keepsS, boundS⟩ := hD.readingCut_parts calculus ht cut points
  obtain ⟨okD, _, _, recordsD, exoD, _, ctlD, keptD, vD, timeD, _⟩ := hD
  obtain ⟨hitsC', invD, _, exoOrdD, boundsD⟩ := ctlD
  have hitsS : S.Hits := okS.1
  have agreeS : H.agrees S.suffix :=
    Segment.suffix_agrees S (Segment.agrees_selected_product C' ht cut points calculus invD.1)
  have genS : S.suffix.GeneratorsAt Z uρ H :=
    (Segment.suffix_generatorsAt S).mpr (Segment.GeneratorsAt.readingCut C'
      (Segment.generatorsAt_last C' (invD.2.2.2.1 _ le_rfl).2) ht cut points)
  have orderS : List.ofFn L'c.exogenous = H.exogenousOrder H.shape.length := exoOrdD
  have readsS : S.BoundaryReads :=
    Segment.BoundaryReads.readingCut calculus
      (PrefixInvariant.boundaryReads invD (Eventually.of_forall hitsC'.fixed_inputs)) ht cut points
  have noS : S.noRestriction := C'.readingCut_noRestriction ht cut points invD.2.1
  have validS : ∀ j c, S.changes[j]? = some c → S.validChange j c :=
    C'.readingCut_valid ht cut points okD.2.2.1
  have hitScaleS : S.hitScale uρ = C'.hitScale uρ ∘ t := C'.readingCut_hitScale ht cut points uρ
  have keptG : J₁.AnchorsKept K G.earlier := by
    show ∀ᶠ a in atTop, J₁.inputAt K G.earlier (K.anchors.point a) =
      J₁.anchors.point (J₁.indexAt K G.earlier a)
    rw [time]
    exact anchors
  have sameScale : ∀ᶠ a in atTop, S.hitScale uρ a = Q.hitScale wρ a :=
    Segment.extend_width_same G S.suffix keptG eqU
  have unitD : ∀ᶠ a in atTop, 0 ≤ C'.hitScale uρ a ∧ C'.hitScale uρ a ≤ 1 := by
    have tend : Tendsto (K.indexAt E C'.earlier) atTop atTop :=
      (Endpoint.indexAt_strictMono C'.earlier).tendsto_atTop
    filter_upwards [tend.eventually regU.vanishes.1,
      (regU.vanishes.2.comp tend).eventually (ge_mem_nhds zero_lt_one)] with a h₁ h₂
    exact ⟨h₁.le, h₂⟩
  have roomS : L'c.RoomAcrossAdded (S.hitScale uρ) π := by
    rw [hitScaleS]
    exact Layout.RoomAcrossAdded.readingCut calculus ht cut points hitsC' roomD unitD inside
  have recsS : L'c.RecordsAcrossAdded (S.hitScale uρ) π precision := by
    rw [hitScaleS]
    exact Layout.RecordsAcrossAdded.readingCut calculus ht cut points recordsAcrossD
  have jacS : L'c.JacobianBound id L'c.anchor (S.hitScale uρ) (H.powers H.shape.length).inverseJacobian := by
    rw [hitScaleS]
    exact Layout.JacobianBound.readingCut calculus (Layout.Bounds.jacobianBound boundsD) ht cut points
  have ownS : L'c.RecordError (S.hitScale uρ)
      (fun a j => K.anchors.point (K.indexAt Z S.earlier a) (L'c.records j)) precision :=
    L'.readingCut_own_error calculus ht cut points ownD
  have keptS : L'c.ExogenousAnchorsKept := keptD.readingCut calculus ht cut points
  have exoS : ∀ j, j ∈ range L'c.exogenous ↔ j ∉ range out.position := exoD
  have recordsS : ∀ j, L'c.records j = out.position (refsD j) := recordsD
  have ordS : ∀ z, S.retention.ordinary z = out.ordinary (B.retention.ordinary z) := keepsS.2.2.2.1
  have freeS : ∀ z, S.retention.free z = out.free (B.retention.free z) := keepsS.2.2.1
  have positionS : ∀ y, S.retention.position y = out.position (B.retention.position y) := by
    intro y
    induction y using Fin.addCases <;> simp [Retention.position, ordS, freeS]
  have projS : ∀ z : Space (K.n + K.k), S.retention.project z = (B.retention.compose out).project z := proj
  -- the composed member as a calculation
  have fullQ : Q.noRestriction := fullG S noS
  have validQ : ∀ j c, Q.changes[j]? = some c → Q.validChange j c := validQG S positionS validS
  have countQ : r = ((G.extend S.suffix).changes.filter Change.isPromotion).length := by
    have h := Segment.extend_suffix_promotions G S
    have hS : r' = (S.changes.filter Change.isPromotion).length := by
      refine okS.2.2.2.1.trans ?_
      apply congrArg List.length
      apply List.filter_congr
      intro c _
      cases c <;> rfl
    omega
  have readsQ : Q.BoundaryReads := readsG S ordS readsS
  have tendQ : Tendsto (J₁.indexAt Z Q.earlier) atTop atTop :=
    (Endpoint.indexAt_strictMono Q.earlier).tendsto_atTop
  have limQ : Tendsto (Q.hitScale wρ) atTop (𝓝 0) := reg.vanishes.2.comp tendQ
  have unitQ : ∀ᶠ a in atTop, 0 < Q.hitScale wρ a ∧ Q.hitScale wρ a ≤ 1 := by
    filter_upwards [tendQ.eventually reg.vanishes.1, limQ.eventually (ge_mem_nhds zero_lt_one)] with a h₁ h₂
    exact ⟨h₁, h₂⟩
  have unitQ' : ∀ᶠ a in atTop, 0 ≤ Q.hitScale wρ a ∧ Q.hitScale wρ a ≤ 1 :=
    unitQ.mono fun _ h => ⟨h.1.le, h.2⟩
  -- the clauses of every layout with the composite bijection
  have Qfree := Layout.bounded_composite_free (C.plain_layout plain dim) Mℓ
  have oldQ : ∀ j, Q.oldFree j = S.oldFree (VV.oldFree (C.oldFree j)) :=
    Segment.bounded_composite_oldFree C plainC VV R₁ ret₁ ins₁ R₂ B ret₂ ins₂ G retG same S freeS
  have jacLower : L'c.JacobianBound id L'c.anchor (Q.hitScale wρ) (H.powers H.shape.length).inverseJacobian :=
    jacS.congr_scale sameScale
  have jacAll := Layout.composite_member_jacobian_all (r := r) C plain hitsC dim VV hitsV Mℓ jacC jacM G S hitsQ hitsS
    clockQ mapQ oldQ L'c (Q.hitScale wρ) unitQ hcS scale jacLower
  have roomAll := Layout.composite_member_roomAcross_all (r := r) G S hitsQ hitsS L'c sameScale roomS
  have recsAll := Layout.composite_member_recordsAcross_all (refs := refs) R₂.earlier
    (R₁.extend VV.suffix).earlier G.earlier passive₂ passiveB cnt₂ hk freshEq inputs₂ G S hitsQ hitsS projS L'c
    refsB recordsS readsCS ((C.plain_layout plain dim).perm.trans Mℓ.perm) Qfree (fun y => C.input (VV.input y))
    mapQ (Segment.chain_input_differentiable C VV S hitsV hitsS) sameScale recsS
  -- the exogenous anchors and the own records of every layout with the composite records
  have keptAll : ∀ L₀ : Layout Q e r, (∀ j, j ∈ range L₀.exogenous ↔ j ∉ range p.position) →
      L₀.ExogenousAnchorsKept := fun L₀ exo₀ =>
    Layout.exogenous_kept_prepend G S L₀ L'c R₂.earlier same passOut addedOut time passFront exo₀ exoS keptS
  have ownAll : ∀ L₀ : Layout Q e r, (∀ j, L₀.records j = p.position (refs j)) →
      L₀.RecordError (Q.hitScale wρ)
        (fun a j => J₁.anchors.point (J₁.indexAt Z Q.earlier a) (L₀.records j)) precision := fun L₀ records₀ =>
    Layout.bounded_composite_own_error R₂.earlier (R₁.extend VV.suffix).earlier mapsB G mapsA matchOut through
      passive₂ passiveB cnt₂ hk freshEq inputs₂ S hitsS projS L'c refsB recordsS L₀ records₀ eqU anchors time ownS
  -- the generators of every such layout are moderate
  have after : ∀ᶠ a in atTop, 0 < Q.hitScale wρ a ∧ (Q.hitScale wρ a)^1 ≤ S.suffix.hitScale uρ a := by
    filter_upwards [unitQ, sameScale] with a h₁ h₂
    refine ⟨h₁.1, ?_⟩
    rw [pow_one]
    exact h₂.symm.le
  have gens : ∀ L₀ : Layout Q e r, (∀ j, L₀.records j = p.position (refs j)) →
      (∀ j, j ∈ range L₀.exogenous ↔ j ∉ range p.position) →
      Q.GeneratorsAt Z wρ (G.compositeProfile H recs) := by
    intro L₀ records₀ exo₀
    have width := Layout.actual_width_comparison L₀ calculus reg hitsQ (keptAll L₀ exo₀) power large
      (ownAll L₀ records₀) room
    exact Segment.compositeProfile_generators G H recs calculus reg keptG charges S.suffix genS 2 1
      (width.mono fun _ h => ⟨h.1, h.2.2.1⟩) after
  -- the layout, its regularity and its control
  obtain ⟨L, records, exo, perm, place, regular, control⟩ :=
    Layout.composite_member_control calculus R₂ refs hrefs same passOut hk G retG keeps S L'c exoS
      ((C.plain_layout plain dim).perm.trans Mℓ.perm) (fun j => VV.oldFree (C.oldFree j)) Qfree oldQ hitsQ fullQ
      validQ countQ readsQ wρ limQ unitQ H order loss π one nonempty family agreeS gens orderS precision
      (fun M permM => by rw [lossEq]; exact jacAll M permM) (fun M _ => roomAll M) recsAll
  have control' : L.Controlled (((G.compositeProfile H recs).ordered G.retention).withPowers powers) wρ order
      (some accuracy) :=
    ⟨control.1, control.2.1, control.2.2.1, control.2.2.2.1,
      Layout.Bounds.weaken_precision control.2.2.2.2 unitQ' enough⟩
  have own : L.RecordError (Q.hitScale wρ)
      (fun a j => J₁.anchors.point (J₁.indexAt Z Q.earlier a) (L.records j)) accuracy :=
    Layout.RecordError.weaken_precision (ownAll L records) unitQ' enough
  have error : ∃ v : ℕ → ℕ, (∀ᶠ a in atTop, V'.index (v a) = Z.index a) ∧
      L.RecordError (wρ ∘ J₁.indexAt Z Q.earlier)
        (fun a j => J.inputAt V' (R₂.extend B.suffix).earlier (V'.anchors.point (v a)) (refs j)) accuracy :=
    ⟨vD ∘ t, ht.tendsto_atTop.eventually timeD,
      Layout.completed_error_of_start (B := R₂.extend B.suffix) (C := Q) clockG records aligned start initial
        (ht.tendsto_atTop.eventually timeD) own⟩
  have nodeG : ∀ i, G.retention.node i = p.node (R₂.retention.node i) := fun _ => by rw [retG]; rfl
  have freeG : ∀ i, G.retention.free i = p.free (R₂.retention.free i) := fun _ => by rw [retG]; rfl
  have ordG : ∀ i, G.retention.ordinary i = p.ordinary (R₂.retention.ordinary i) := fun _ => by rw [retG]; rfl
  have slotG : ∀ i, G.retention.slot i = p.slot (R₂.retention.slot i) := fun _ => by rw [retG]; rfl
  have measured := MeasuredMember.prepend_of_parts R₂ B okS keepsS boundS G clockG nodeG freeG ordG slotG same
    names expo eqU L regular records exo (output regular.1 okS.1) control' (keptAll L exo) error
  have shapesS : List.Forall₂ (Shape.extended out.node out.free) B.shape
      ((S.changes.take B.changes.length).filterMap Change.shape) := by
    have eq := C'.readingCut_take_shapes ht cut points B.changes.length
    rw [← eq] at shapesD
    exact shapesD
  exact ⟨L, measured, own, Segment.shapes_prepend R₂ B G S shapesG same shapesS, roomAll L,
    (recsAll L records perm).weaken_precision unitQ' enough⟩

end Layout

#print axioms Segment.extend_suffix_promotions
#print axioms Layout.RecordsAcrossAdded.weaken_precision
#print axioms Layout.composite_member_measured

end Hilbert16.CleanRoom
