import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CoarseCut
import Hilbert16.CleanRoom.CoarseIdentity
import Hilbert16.CleanRoom.CoarseProduct
import Hilbert16.CleanRoom.CommonCorrection
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.EmptyRecords
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorPowers
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.IdentityLayout
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReadingCut
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RegularFloors
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedLeadingSize
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RestrictionPlain
import Hilbert16.CleanRoom.UnchangedLayout
import Hilbert16.CleanRoom.UnchangedProfile
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.Retest.PrefixSupport
/-! # The negligible alternative on a selected leading monomial -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- Failure of a fixed eventual lower power gives a diagonal selection
on which every fixed upper power holds. -/
theorem visible_or_negligible_selection (δ : NumericalWidth) (v : ℕ → ℝ) :
    Visible δ v ∨ ∃ (s : ℕ → ℕ) (hs : StrictMono s),
      0 < s 0 ∧ FloorNegligible (alongFloor δ s hs) (v ∘ s) := by
  by_cases visible : Visible δ v
  · exact Or.inl visible
  right
  have often (k : ℕ) : ∃ᶠ a in atTop, |v a| < δ.value a ^ (k + 1) := by
    by_contra no
    apply visible
    refine ⟨k+1, Nat.succ_pos _, ?_⟩
    rw [Filter.not_frequently] at no
    exact no.mono fun a h => le_of_not_gt h
  obtain ⟨t, ht, bound⟩ := extraction_forall_of_frequently often
  let s (a : ℕ) := t (a+1)
  have hs : StrictMono s := fun a b h => ht (Nat.add_lt_add_right h 1)
  refine ⟨s, hs, (Nat.zero_le (t 0)).trans_lt (ht Nat.zero_lt_one), ?_⟩
  intro N
  filter_upwards [eventually_ge_atTop N] with a ha
  change ‖v (t (a+1))‖ ≤ δ.value (t (a+1)) ^ N
  rw [Real.norm_eq_abs]
  exact (bound (a+1)).le.trans (pow_le_pow_of_le_one (δ.positive _).le (δ.small _) (by omega))

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Segment

/-- The selected active block retains every input and slot. -/
def selectPrefix (X : Endpoint source) (s : ℕ → ℕ) (hs : StrictMono s) :
    Segment X X (X.select s hs) where
  retention := Retention.identity X
  clock := id
  initial := Or.inl ⟨rfl, HEq.rfl, rfl⟩
  earlier := X.history.subsequence_earlier s hs
  sameFlag := rfl
  sameFree := rfl
  changes := [.select]
  expands := (X.history.subsequence_instructions s hs).symm

theorem selectPrefix_hits (X : Endpoint source) (s : ℕ → ℕ) (hs : StrictMono s) :
    (selectPrefix X s hs).Hits := by
  let B := selectPrefix X s hs
  have plain : B.Plain := ⟨rfl, rfl⟩
  apply plain.hits
  intro a
  rw [plain.input, plain.index]
  change X.inputAt (X.select s hs) B.earlier ((X.select s hs).anchors.point a) =
    X.anchors.point (X.indexAt (X.select s hs) B.earlier a)
  erw [X.history.subsequence_inputAt s hs B.earlier, X.history.subsequence_indexAt s hs B.earlier]
  rfl

/-- A plain exact segment has the same selected start anchors. -/
theorem Plain.referenceAligned {X V : Endpoint source} {B : Segment X X V} (plain : B.Plain) (hits : B.Hits) :
    B.ReferenceAligned := by
  apply Eventually.of_forall
  intro a
  have eq := hits.exact_hit a
  rw [plain.input,plain.index] at eq
  exact eq

theorem selectPrefix_referenceAligned (X : Endpoint source) (s : ℕ → ℕ) (hs : StrictMono s) :
    (selectPrefix X s hs).ReferenceAligned :=
  Plain.referenceAligned ⟨rfl,rfl⟩ (selectPrefix_hits X s hs)

theorem selectPrefix_committed (X : Endpoint source) (i : Fin (X.d+1))
    (s : ℕ → ℕ) (hs : StrictMono s) :
    (selectPrefix X s hs).committed i [] [] ∧
      References (selectPrefix X s hs) (Layout.identity X).records := by
  let B := selectPrefix X s hs
  have same : X.SameInputs (X.select s hs) := by
    refine ⟨B.earlier, rfl, ?_⟩
    intro x j
    erw [X.history.subsequence_inputAt s hs B.earlier]
    rfl
  have empty : B.shape = [] := rfl
  let L := B.unchangedLayout same empty
  have added : B.retention.addedCount = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun j => j.2 ⟨j.1, Retention.identity_position X j.1⟩⟩
  have reg : L.Regular := by
    refine ⟨selectPrefix_hits X s hs, ?_, ?_, rfl, Eventually.of_forall fun a => ?_⟩
    · intro l
      simp [B, selectPrefix]
    · intro j c hc
      have mem := List.mem_of_getElem? hc
      obtain rfl := List.mem_singleton.mp mem
      trivial
    · rw [B.unchangedLayout_square same empty, fderiv_id]
      exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  constructor
  · refine ⟨0, ?_⟩
    have cast {e : ℕ} (h : e = 0) (M : Layout B e 0) (valid : M.Regular) :
        ∃ M' : Layout B 0 0, M'.Regular ∧ M'.consumes ∧ (([] : List (PendingStep X.m X.k)) = [] ∨ ([] : List (PendingStep X.m X.k)) = [.thickness]) := by
      subst e
      exact ⟨M, valid, M.consumes_empty, Or.inl rfl⟩
    exact cast added L reg
  · exact (identity_committed X i).2

end Segment

namespace FloorPlan

variable {X : Endpoint source} {s : ℕ → ℕ} (hs : StrictMono s)

/-- Regard the very same saturated extension of a selected flag as an
extension of the original flag, composing its reference indices. -/
def fromSelected (R : FloorPlan (X.select s hs)) : FloorPlan X where
  extension := {
    scaleCount := R.extension.scaleCount
    freeCount := R.extension.freeCount
    ordinaryCount := R.extension.ordinaryCount
    signature := R.extension.signature
    flag := R.extension.flag
    subsequence := s ∘ R.extension.subsequence
    strictMono := hs.comp R.extension.strictMono
    oldNode := R.extension.oldNode
    old_scale := R.extension.old_scale
    old_dependent := R.extension.old_dependent
    old_background := R.extension.old_background
    old_coefficient := R.extension.old_coefficient
    no_new_old_terms := R.extension.no_new_old_terms
    saturated := R.extension.saturated
    retainedOrdinary := R.extension.retainedOrdinary
    retained_values := R.extension.retained_values }
  free := R.free
  preserves := R.preserves
  ordinary := R.ordinary
  retained := R.retained
  centered := R.centered
  exponent := R.exponent
  strict := R.strict
  remainder := R.remainder

theorem fromSelected_value (R : FloorPlan (X.select s hs)) :
    (R.fromSelected hs).value = R.value := by
  funext a
  simp only [FloorPlan.value, FloorPlan.unit, fromSelected]
  split <;> rfl

theorem fromSelected_realizes (R : FloorPlan (X.select s hs)) (δ : NumericalWidth)
    (ok : R.Realizes (Segment.identity (X.select s hs)) (alongFloor δ s hs)) :
    (R.fromSelected hs).Realizes (Segment.selectPrefix X s hs) δ := by
  unfold Realizes at ok ⊢
  rw [fromSelected_value]
  exact ok

theorem fromSelected_permitted (R : FloorPlan (X.select s hs))
    (ok : R.Permitted (Segment.identity (X.select s hs)) []) :
    (R.fromSelected hs).Permitted (Segment.selectPrefix X s hs) [] := by
  obtain ⟨U,N,d,c,Z,D,H,g,q,size,prim,node,free,rows,u,v,t,hu,hv,ht,centers,clock,corr,room⟩ := ok
  refine ⟨U,N,d,c,Z,D,H,g,q,size,prim,node,free,rows,u,v,t,hu,hv,ht,centers,?_,corr,?_⟩
  · intro a
    obtain ⟨atV,atI,atY,ords,frees⟩ := clock a
    have same : R.extension.subsequence (u a) = v a := by
      rw [(X.select s hs).indexAt_self] at atI
      exact atI
    refine ⟨atV, ?_, atY, ords, frees⟩
    change s (R.extension.subsequence (u a)) = _
    erw [X.history.subsequence_indexAt s hs, same]
  · unfold addedRoom at room ⊢
    rw [fromSelected_value]
    exact room

/-- Restrict the chosen reference flag and its numerical floor to the
same increasing subsequence, keeping the analytic background expressions. -/
def selectReferences (R : FloorPlan X) (u : ℕ → ℕ) (hu : StrictMono u) : FloorPlan X where
  extension := {
    scaleCount := R.extension.scaleCount
    freeCount := R.extension.freeCount
    ordinaryCount := R.extension.ordinaryCount
    signature := R.extension.signature
    flag := Hilbert16.FlagSequences.restrictFlag R.extension.flag u hu
    subsequence := R.extension.subsequence ∘ u
    strictMono := R.extension.strictMono.comp hu
    oldNode := R.extension.oldNode
    old_scale := fun a => R.extension.old_scale (u a)
    old_dependent := R.extension.old_dependent
    old_background := fun a => R.extension.old_background (u a)
    old_coefficient := R.extension.old_coefficient
    no_new_old_terms := R.extension.no_new_old_terms
    saturated := R.extension.saturated.reindex u hu
    retainedOrdinary := R.extension.retainedOrdinary
    retained_values := fun a => R.extension.retained_values (u a) }
  free := R.free
  preserves := R.preserves
  ordinary := R.ordinary
  retained := R.retained
  centered := R.centered
  exponent := R.exponent
  strict := R.strict
  remainder := R.remainder

theorem selectReferences_value (R : FloorPlan X) (u : ℕ → ℕ) (hu : StrictMono u) :
    (R.selectReferences u hu).value = R.value ∘ u := by
  funext a
  simp only [FloorPlan.value, FloorPlan.unit, selectReferences, Hilbert16.FlagSequences.restrictFlag, Function.comp_apply]
  split <;> rfl

theorem selectReferences_width (R : FloorPlan X) (u : ℕ → ℕ) (hu : StrictMono u) :
    (R.selectReferences u hu).width = R.width := by
  simp only [FloorPlan.width, selectReferences]
  split <;> rfl

theorem selectReferences_widthAt (R : FloorPlan X) (u : ℕ → ℕ) (hu : StrictMono u) (d : ℕ) :
    (R.selectReferences u hu).widthAt d = R.widthAt d := by
  simp only [FloorPlan.widthAt,selectReferences]
  split <;> rfl

theorem selectReferences_realizes (R : FloorPlan X) (δ : NumericalWidth)
    (ok : R.Realizes (Segment.selectPrefix X s hs) δ) (u : ℕ → ℕ) (hu : StrictMono u) :
    (R.selectReferences u hu).Realizes (Segment.identity X) δ := by
  unfold Realizes at ok ⊢
  rw [selectReferences_value]
  obtain ⟨lim,c,K,hc,hK,comp⟩ := ok
  exact ⟨lim.comp hu.tendsto_atTop, c, K, hc, hK, hu.tendsto_atTop.eventually comp⟩

/-- A permitted realization of the selected block has a common
reference clock. On this clock it is also permitted at the original chart. -/
theorem selectReferences_permitted (R : FloorPlan X)
    (ok : R.Permitted (Segment.selectPrefix X s hs) []) :
    ∃ (u v : ℕ → ℕ) (hu : StrictMono u), StrictMono v ∧
      R.extension.subsequence ∘ u = s ∘ v ∧
      (R.selectReferences u hu).Permitted (Segment.identity X) [] := by
  obtain ⟨U,N,d,c,Z,D,H,g,q,size,prim,node,free,rows,u,v,t,hu,hv,ht,centers,clock,corr,room⟩ := ok
  let B := Segment.selectPrefix X s hs
  have tick : X.indexAt (X.select s hs) B.earlier = s :=
    X.history.subsequence_indexAt s hs B.earlier
  have sync : R.extension.subsequence ∘ u = s ∘ v := by
    funext a
    exact (clock a).2.1.trans (congrFun tick (v a))
  refine ⟨u,v,hu,hv,sync,?_⟩
  have first : (X.select s hs).first = X.first := X.first_selectAnchors s hs
  have size' : N - X.first.n = R.extension.ordinaryCount - X.n := by rw [← first]; exact size
  have rows' : R.primitiveRows (Z 0).core (size' ▸ Nat.sub_le N X.first.n) := rows
  clear rows size
  unfold correctedAt at corr
  generalize hQ : (X.select s hs).first = Q at g prim node free clock corr
  have firstQ : Q = X.first := hQ.symm.trans first
  clear hQ
  subst Q
  -- The only appended instruction is a selection, so all earlier
  -- corrected inputs in the prefix have the same test and clock.
  refine ⟨U,N,d,c,Z,D,H,g,q,size',prim,node,free,rows',id,s ∘ v,t,
    strictMono_id,hs.comp hv,ht,?_,?_,?_,?_⟩
  · intro center h
    simp at h
  · intro a
    obtain ⟨atV,atI,atY,ords,frees⟩ := clock a
    refine ⟨atV, ?_, atY, ords, frees⟩
    rw [X.indexAt_self]
    exact congrFun sync a
  · intro C start later adjust
    have later' := later.trans B.earlier
    obtain ⟨y,hit,fixed,reg,rad,pr,small⟩ := corr C start later' adjust
    refine ⟨y,?_,fixed,reg,rad,pr,small⟩
    intro a
    have eq : C.indexAt (X.select s hs) later' (v a) = C.indexAt X later (s (v a)) := by
      rw [Endpoint.indexAt_trans later B.earlier, Function.comp_apply, tick]
    simpa only [Function.comp_apply, eq] using hit a
  · unfold addedRoom at room ⊢
    rw [selectReferences_value]
    exact room

/-- The selected flag has the same analytic definition of every new
background row. Its matched chart is a chart of the original plan
with the composed reference clock. -/
theorem selectReferences_onChart (R : FloorPlan X) (u : ℕ → ℕ) (hu : StrictMono u)
    {goal : ∀ J : Endpoint source, Retention X J → (ℕ → ℕ) → StageWidth J → Prop}
    (h : (R.selectReferences u hu).OnChart goal) : R.OnChart goal := by
  obtain ⟨U,d,Y,D,H,p,t,ht,node,free,ordinary,points,scales,added,start,reg,width,all⟩ := h
  rw [selectReferences_widthAt] at reg width
  rw [selectReferences_value] at width
  exact ⟨U,d,Y,D,H,p,u ∘ t,hu.comp ht,node,free,ordinary,points,scales,added,start,reg,width,all⟩

end FloorPlan

namespace Retention.Starts

variable {X J : Endpoint source} {p : Retention X J} {s v : ℕ → ℕ}
  (hs : StrictMono s) (hv : StrictMono v) (positive : 0 < s 0)
  (start : p.Starts (s ∘ v))

include start hv positive

/-- The synchronized selection is the last paired instruction of the
completed history. Its comparison of the first charts is that of the
original retest. -/
theorem paired_selection {t : ℕ → ℕ} (ht : StrictMono t) :
    (p.selectAnchors hs ht).Starts (v ∘ t) := by
  rcases start with ⟨_,_,eq⟩ | ⟨chron,_,_,Q,g,front,compared,ins⟩
  · have zero := congrFun eq 0
    change s (v 0) = 0 at zero
    exact False.elim ((positive.trans_le (hs.monotone (Nat.zero_le (v 0)))).ne' zero)
  · have chron' := p.general_selectAnchors hs ht chron (hv.comp ht)
      (Eventually.of_forall fun _ => rfl)
    refine Or.inr ⟨chron',chron'.1.formulas,chron'.1.leading,?_⟩
    unfold Retention.FirstCompared
    rw [Endpoint.first_selectAnchors]
    exact ⟨Q,g,⟨front.1.selectAnchors t ht,front.2⟩,compared,ins⟩

/-- Retest the selected prefix, then use an ordinary product cut to
obtain a whole family on the same initial power room. -/
theorem selected_family (literal : p.LiteralStart (s ∘ v)) (calculus : Packages.FormulaPacketClosure source)
    (i : Fin (X.d+1)) (w : StageWidth J) (reg : w.Regular J)
    (small : ∀ nz : ¬ (J.slots (p.slot i)).core.tree.array.IsZero,
      ∀ N : ℕ, ∀ᶠ a in atTop,
        |J.leadingSize (p.slot i) nz a| ≤ w.current J (J.anchors.point a) ^ N)
    (room : ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn J.anchors.point (w.current J ∘ J.anchors.point)
      pw (frozenSlice p.free J.anchors.point) J.field.core.realDomain)
    (M order : ℕ) :
    ∃ D : PrefixData J, ∀ accuracy, Reached source fun E =>
      ∃ (C : Segment X J E) (e : ℕ) (L : Layout C e 0),
        CoarseMember i (Segment.selectPrefix X s hs) [] .nil (Layout.identity X).records
          p (s ∘ v) w M order accuracy D C L := by
  obtain ⟨pw,power,available⟩ := room
  obtain ⟨U,W,δ,inside,test,pos,fixed⟩ := start.coarse_product calculus i reg small M
  have hits : ∀ᶠ a in atTop, J.anchors.point a ∈ productSet U W := by
    filter_upwards [fixed] with a ha
    exact ha _ (J.anchors.admissible a) (by simpa) (fun _ => rfl)
  obtain ⟨N,tail⟩ := eventually_atTop.mp (hits.and start.project_anchors)
  let t (a : ℕ) := a+N
  have ht : StrictMono t := fun a b h => Nat.add_lt_add_right h _
  have points (a : ℕ) : J.anchors.point (t a) ∈ productSet U W :=
    (tail _ (Nat.le_add_left N a)).1
  have proj (a : ℕ) : p.project (J.anchors.point (t a)) = X.anchors.point ((s ∘ v) (t a)) :=
    (tail _ (Nat.le_add_left N a)).2
  let K := (J.history.subsequence t ht).endpoint
  have cut := (calculus.1 K).2.2 U W inside points
  obtain ⟨positiveWidth,lim⟩ := reg.vanishes
  have units := positiveWidth.and (lim.eventually (ge_mem_nhds one_pos))
  have restricted := available.cut_of_fixed_radius units pos fixed ht.tendsto_atTop
  let C := start.restricted ht cut points
  let E := (J.selectedCut ht cut points).endpoint
  let B := Segment.selectPrefix X s hs
  have map : C.atStart = id := (J.readingSegment_maps ht cut points).1
  have tick : J.indexAt E C.earlier = t := (J.readingSegment_maps ht cut points).2
  have same : J.SameInputs E := by
    refine ⟨C.earlier,rfl,?_⟩
    change ∀ x j, C.atStart x j = x j
    rw [map]
    exact fun _ _ => rfl
  have empty : C.shape = [] := rfl
  have hit : C.Hits := start.restricted_hits ht cut points proj fun x hx => (test x hx).1
  let L := C.unchangedLayout same empty
  have valid : L.Regular := Segment.regular_on_cut (C := C) (U := U) (W := W) same empty hit rfl
  let ρ := w.current J ∘ J.anchors.point
  have radius : C.hitScale ρ = ρ ∘ t := by rw [Segment.hitScale,tick]
  have positiveHit : ∀ᶠ a in atTop, 0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1 := by
    rw [radius]
    exact ht.tendsto_atTop.eventually units
  have roomHit : RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
      E.field.core.realDomain := by
    rw [radius]
    exact restricted
  have paid : C.chargesAtHits ρ := by
    intro γ seen
    change γ ∈ ([] : List (Space J.m)) at seen
    cases seen
  have bounds := Segment.unchanged_controlled calculus same empty hit valid.2.1 paid
    (by rw [radius]; exact lim.comp ht.tendsto_atTop) positiveHit power roomHit order
  have field : ∀ x ∈ E.field.core.realDomain,
      0 < w.current J (C.atStart x) ∧
        |(E.slots (C.outputSlot i valid.1.slots)).value x| ≤ w.current J (C.atStart x) ^ M := by
    intro x hx
    rw [map]
    obtain ⟨_,hpos,bound⟩ := test x hx
    refine ⟨hpos,?_⟩
    have value := C.earlier.slot (p.slot i) (C.outputSlot i valid.1.slots) rfl x hx
    change (E.slots (C.outputSlot i valid.1.slots)).value x = (J.slots (p.slot i)).value (C.atStart x) at value
    rw [map] at value
    rw [value]
    exact bound
  have gstart := start.paired_selection hs hv positive ht
  have hK : K.Earlier E := (J.history.subsequence t ht).narrow_earlier U W cut points
  have Kstage : K = C.stage B.changes.length := by
    change K = E.atStep (J.instructions.length + 1)
    have len : K.path.length = J.instructions.length + 1 := by
      have steps := J.history.subsequence_instructions t ht
      have lens := congrArg List.length steps
      simp only [Endpoint.instructions, List.length_map, List.length_append, List.length_singleton] at lens
      rw [Endpoint.instructions,List.length_map]
      exact lens
    rw [← len, hK.atStep_length]
  have keep : KeepsActive B [] p (s ∘ v) w C := by
    refine ⟨rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
    apply K.reached
    exact ⟨J.history.subsequence_earlier t ht,hK,p.selectAnchors hs ht,v ∘ t,gstart,
      HEq.rfl,HEq.rfl,fun _ => rfl,Kstage,B.changes.length,Segment.QuietPrelude.refl (by change 1 ≤ 2; omega),.nil,Or.inl rfl⟩
  have vclock : ∀ᶠ a in atTop, (X.select s hs).index (v (t a)) = E.index a := by
    filter_upwards [C.reference_clock] with a ha
    change X.index (s (v (t a))) = E.index a
    change X.index ((s ∘ v) (J.indexAt E C.earlier a)) = E.index a at ha
    rw [tick] at ha
    exact ha
  refine ⟨C.unchangedProfile pw,fun accuracy => ?_⟩
  have aligned : C.ReferenceAligned := by
    apply Eventually.of_forall
    intro a
    change C.atStart (J.anchors.point (t a)) = J.anchors.point (J.indexAt E C.earlier a)
    exact (congrFun map (J.anchors.point (t a))).trans
      (congrArg J.anchors.point (congrFun tick a).symm)
  have old := Segment.coarse_identity_member i w reg M accuracy empty literal valid
    (L.exogenousAnchorsKept_of_aligned aligned) field bounds
  obtain ⟨⟨ok,_,consumes,records,extra,field,control,exogenous,_,_,_⟩,_⟩ := old
  apply E.reached
  refine ⟨C,_,L,⟨⟨ok,keep,consumes,records,extra,field,control,exogenous,v ∘ t,vclock,?_⟩,Or.inl rfl,literal⟩⟩
  exact L.recordError_empty ((Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually
    (reg.vanishes.1.mono fun _ h => h.le)) _ accuracy

end Retention.Starts

namespace InductionCases

/-- The immediate negligible exit after an increasing selection.
The active plan commits that selection. Every admitted floor is
restricted to its common reference clock before using the initial
room, and both histories retain that same selection in the member. -/
theorem coarse_of_selected_leading (calculus : Packages.FormulaPacketClosure source)
    (retest : Retests source) (insert : InsertFloor source) (room : InitialRoom source)
    (X : Endpoint source) (i : Fin (X.d+1)) (δ : NumericalWidth)
    (s : ℕ → ℕ) (hs : StrictMono s) (positive : 0 < s 0)
    (small : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
      FloorNegligible (alongFloor δ s hs) (X.leadingSize i nz ∘ s)) : CoarseOutput X i δ := by
  let V := X.select s hs
  let B := Segment.selectPrefix X s hs
  apply X.reached
  apply V.reached
  obtain ⟨committed,refs⟩ := Segment.selectPrefix_committed X i s hs
  refine ⟨B,0,(Layout.identity X).records,[],[],committed,refs,Segment.selectPrefix_referenceAligned X s hs,
    Or.inl ⟨rfl, HEq.rfl, rfl⟩,?_,?_⟩
  · obtain ⟨R,ok,permit⟩ := insert retest V (alongFloor δ s hs)
    exact ⟨R.fromSelected hs,R.fromSelected_realizes hs δ ok,R.fromSelected_permitted hs permit⟩
  intro R ok permit
  obtain ⟨u,v,hu,hv,sync,perm⟩ := R.selectReferences_permitted hs permit
  let R' := R.selectReferences u hu
  have realize := R.selectReferences_realizes hs δ ok u hu
  have onChart := room retest X δ R' realize perm
  apply R.selectReferences_onChart u hu
  obtain ⟨U,d,Y,D,H,p,t,ht,node,free,ordinary,points,scales,added,start,reg,width,all⟩ := onChart
  refine ⟨U,d,Y,D,H,p,t,ht,node,free,ordinary,points,scales,added,start,reg,width,?_⟩
  intro w same new moderate M order
  have sync' : R'.extension.subsequence ∘ t = s ∘ (v ∘ t) := congrArg (· ∘ t) sync
  have literal : p.LiteralStart (s ∘ (v ∘ t)) := sync' ▸ start
  let start := start.starts
  have start' : p.Starts (s ∘ (v ∘ t)) := literal.starts
  have negligible (nz' : ¬ (H.endpoint.slots (p.slot i)).core.tree.array.IsZero) :
      ∀ N : ℕ, ∀ᶠ a in atTop,
        |H.endpoint.leadingSize (p.slot i) nz' a| ≤ w.current H.endpoint (D.point a) ^ N := by
    have nz : ¬ (X.slots i).core.tree.array.IsZero := fun h => nz' (start.formal_zero h)
    obtain ⟨_,read⟩ := start'.leading_size nz
    obtain ⟨L,_,_,_,powers⟩ := realize.powers
    intro N
    filter_upwards [read, ht.tendsto_atTop.eventually powers,
      (hv.comp ht).tendsto_atTop.eventually (small nz (L * (2*N))),
      reg.square_le new same.symm,width] with a reading power bound comparison value
    change ‖X.leadingSize i nz (s (v (t a)))‖ ≤ δ.value (s (v (t a))) ^ (L * (2*N)) at bound
    rw [Real.norm_eq_abs,pow_mul] at bound
    have lower : δ.value (s (v (t a))) ^ L ≤ R'.value (t a) := by
      have eq := congrFun sync' a
      change R'.extension.subsequence (t a) = s (v (t a)) at eq
      have lower := power.1
      change δ.value (R'.extension.subsequence (t a)) ^ L ≤ R'.value (t a) at lower
      rwa [eq] at lower
    have upper := bound.trans (pow_le_pow_left₀ (pow_pos (δ.positive _) _).le lower _)
    rw [pow_mul, ← value] at upper
    rw [reading]
    exact upper.trans (pow_le_pow_left₀ (sq_nonneg _) comparison N)
  rw [sync']
  obtain ⟨profile,members⟩ := start'.selected_family hs (hv.comp ht) positive literal calculus i w new negligible
    (all w same new moderate) M (max order 2)
  exact ⟨profile,.nil,members⟩

/-- A leading monomial either stays above a fixed numerical floor
power or gives an immediate coarse family after selecting a tail. -/
theorem leading_visible_or_coarse (calculus : Packages.FormulaPacketClosure source)
    (retest : Retests source) (insert : InsertFloor source) (room : InitialRoom source)
    (X : Endpoint source) (i : Fin (X.d+1)) (δ : NumericalWidth) :
    (∀ nz : ¬ (X.slots i).core.tree.array.IsZero, Visible δ (X.leadingSize i nz)) ∨
      CoarseOutput X i δ := by
  classical
  by_cases zero : (X.slots i).core.tree.array.IsZero
  · exact Or.inl fun nz => (nz zero).elim
  rcases visible_or_negligible_selection δ (X.leadingSize i zero) with visible | ⟨s,hs,pos,small⟩
  · exact Or.inl fun _ => visible
  · exact Or.inr (coarse_of_selected_leading calculus retest insert room X i δ s hs pos fun _ => small)

end InductionCases

#print axioms visible_or_negligible_selection
#print axioms Segment.selectPrefix_committed
#print axioms FloorPlan.fromSelected_realizes
#print axioms FloorPlan.fromSelected_permitted
#print axioms FloorPlan.selectReferences_realizes
#print axioms FloorPlan.selectReferences_permitted
#print axioms FloorPlan.selectReferences_onChart
#print axioms Retention.Starts.paired_selection
#print axioms Retention.Starts.selected_family
#print axioms Segment.Plain.referenceAligned
#print axioms Segment.selectPrefix_referenceAligned
#print axioms InductionCases.coarse_of_selected_leading
#print axioms InductionCases.leading_visible_or_coarse

end Hilbert16.CleanRoom
