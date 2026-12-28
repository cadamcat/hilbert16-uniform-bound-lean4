import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedBoundaryRead
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.BoundedPlainVisibleComposition
import Hilbert16.CleanRoom.Tools.ClosedHits
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedReaders
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ComposedHits
import Hilbert16.CleanRoom.Tools.ComposedLayout
import Hilbert16.CleanRoom.Tools.ComposedRegularPrefix
import Hilbert16.CleanRoom.Tools.ComposedSquare
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.ExactReplayCut
import Hilbert16.CleanRoom.Tools.ExactReplayCutNear
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.LiteralSlots
import Hilbert16.CleanRoom.Tools.NearCutKeepsSlices
import Hilbert16.CleanRoom.Tools.PlainTerminalProfile
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.ReplayCutLayout
import Hilbert16.CleanRoom.Tools.ReplayedAdmission
import Hilbert16.CleanRoom.Tools.ResponseOnCut
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.SegmentFreeForward
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StoredRecordReads
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.VisibleChartAssembly
import Hilbert16.CleanRoom.Tools.VisibleComposedSegment
import Hilbert16.Retest.PrefixSupport
/-! # A completed structural prefix followed by a calculation on a closed start

The prefix is unchanged at its start and consists of structural changes, with a
uniform inverse Jacobian. It is replayed on a closed start of its end: every
replayed change is structural or quiet, so its admission needs no comparison of
backgrounds, and the start of the replay is the closed start of the prefix
itself. The calculation which follows stores its start; it is read on a selected
product cut, and the composed calculation is regular, closed, and hits the
original chart with the original root maps.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:69–98,233–269,750–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Retention

/-- A structural list replayed along a start is admitted change by change: the
partners of structural changes are structural or thickness changes, and the
changes between them are quiet. -/
theorem ReplayedAlong.admission_structural {X I E J K : Endpoint source} {p : Retention E K}
    {s : ℕ → ℕ} {q : Retention I J} {B : Segment X I E} {C : Segment X J K} {σ : ℕ → ℕ}
    (rep : p.ReplayedAlong s q B C σ)
    (valid : ∀ i c, B.changes[i]? = some c → B.validChange i c)
    (structural : ∀ c ∈ B.changes, c.Structural) :
    ∀ j c, C.changes[j]? = some c → C.validChange j c := by
  intro j c' new
  by_cases partner : ∃ i < B.changes.length, σ i = j
  · obtain ⟨i, hi, rfl⟩ := partner
    obtain ⟨_, pair₀, _⟩ := rep.2.2.1 i hi
    obtain ⟨c, old⟩ : ∃ c, B.changes[i]? = some c := ⟨_, List.getElem?_eq_getElem hi⟩
    have pair : LiftedReplay source (K.n-E.n) q.free c c' := by
      have l : B.changes[i] = c := (List.getElem?_eq_some_iff.mp old).2
      have r : C.changes[σ i] = c' := (List.getElem?_eq_some_iff.mp new).2
      rw [← l, ← r]
      exact pair₀
    rcases pair.1.2.2.2.2.1 with kind | promoted
    · exact rep.nonpromotion_admission old new (valid i _ old) pair kind
    cases c' <;> try exact Bool.noConfusion (show false = true from promoted)
    case promotion d' a' v' c'' =>
      cases c <;> try exact Bool.noConfusion (show false = true from pair.1.2.2.1)
      case promotion d a v cOld =>
        have h := structural _ (List.mem_of_getElem? old)
        contradiction
  · push_neg at partner
    have hj := (List.getElem?_eq_some_iff.mp new).1
    obtain ⟨quiet, _⟩ := rep.2.2.2.2 j hj partner
    have r : C.changes[j] = c' := (List.getElem?_eq_some_iff.mp new).2
    rw [r] at quiet
    exact C.validChange_of_quiet j quiet

end Retention

private theorem structural_promotions_zero {U V D : Endpoint source} (S : Segment U V D)
    (structural : ∀ c ∈ S.changes, c.Structural) : S.promotionCount = 0 := by
  unfold Segment.promotionCount
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c mem
  have h := List.mem_filter.mp mem
  have ok := structural c h.1
  cases c <;> first | exact ok | contradiction | simp at h

/-- The layout of an unchanged structural prefix with a uniform inverse
Jacobian is regular. -/
theorem InductionCases.RegularPrefixReceipt.plain_regular {X U : Endpoint source} {C : Segment X X U}
    {i : Fin (X.d+1)} {p : ℕ} (receipt : InductionCases.RegularPrefixReceipt C i p)
    (structural : ∀ c ∈ C.changes, c.Structural) :
    (C.plain_layout receipt.plain receipt.dimension).Regular := by
  refine ⟨receipt.hits, receipt.full,
    fun j c h => C.validChange_of_structural j c (structural c (List.mem_of_getElem? h)),
    (structural_promotions_zero C structural).symm.trans
      (congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl))), ?_⟩
  obtain ⟨_,_,h⟩ := receipt.jacobian
  exact h.mono fun _ h => h.1

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A completed unchanged structural prefix with a uniform inverse Jacobian,
followed by a calculation in its own scale on a closed start of the end of the
prefix which stores its start: the composed calculation is regular and closed,
and hits the original chart with the original root maps.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:69–98,233–269,750–816`. -/
theorem closedRegular_of_plain_prefix
    {X E I' E' : Endpoint source} (i : Fin (X.d+1)) {p : ℕ} {C : Segment X X E}
    (receipt : InductionCases.RegularPrefixReceipt C i p) (structural : ∀ c ∈ C.changes, c.Structural)
    {S : Segment E I' E'} {r' : ℕ} {L' : Layout S 0 r'} (okS : L'.Regular) (storedS : S.StoredStart)
    (ρ : ℕ → ℝ) (unitsS : ∀ᶠ a in atTop, 0 < S.hitScale ρ a ∧ S.hitScale ρ a ≤ 1) {pw loss : ℕ}
    (roomS : RoomIn E'.anchors.point (S.hitScale ρ) pw (frozenSlice S.oldFree E'.anchors.point)
      E'.field.core.realDomain)
    (jacS : L'.JacobianBound id L'.anchor (S.hitScale ρ) loss)
    (here : S.retention.FrontStage S.clock)
    (closedPairs : Retention.ClosedPairs S.retention S.clock true true E.path I'.path)
    (Pr : ∀ D : Endpoint source, Fin (D.d+1) → Prop)
    (transfer : ∀ {D : Endpoint source} {s : ℕ → ℕ} (hs : StrictMono s) {U : Set (Space D.n)}
      {V : Set (Space D.k)} (cut : Stage.cuttable D.slots U V)
      (points : ∀ a, D.anchors.point (s a) ∈ productSet U V) (j : Fin (D.d+1)),
      Pr D j → Pr (D.selectedCut hs cut points).endpoint j)
    (atEnd : Pr E' (S.outputSlot (C.outputSlot i receipt.hits.slots) okS.1.slots)) :
    ∃ (J D : Endpoint source) (W : Segment X J D) (r'' : ℕ) (M : Layout W 0 r'') (ok : M.Regular),
      0 < W.shape.length ∧ W.retention.Closed W.clock ∧ D.HitsOf X W.input W.index ∧
        Pr D (W.outputSlot i ok.1.slots) ∧
        (E'.history.chain.cutsKeepSlices → D.history.chain.cutsKeepSlices) := by
  let L := C.plain_layout receipt.plain receipt.dimension
  have okC : L.Regular := receipt.plain_regular structural
  have hitsC := okC.1
  have hitsS := okS.1
  have validC := okC.2.2.1
  have active := receipt.active
  have jacC : L.JacobianBound id L.anchor (fun _ => 1) 0 := receipt.jacobian
  have pass : S.retention.Passive := here.2.1
  obtain ⟨J,later,q,t,qclosed,_,insertion,slots,tclock,maps,_,replay⟩ :=
    Retention.Closed.replayed_blocks here closedPairs C
  have compStart : (C.retention.compose q).Closed (C.clock ∘ t) := by
    rw [receipt.plain.1, receipt.plain.2]
    exact qclosed
  obtain ⟨V,ret,vclock,_,σ,rep⟩ := replay compStart.starts
  have wholePairs := rep.2.2.2.1 C.changes.length le_rfl
  rw [List.take_length, rep.2.1, List.take_length] at wholePairs
  have validV := rep.admission_structural validC structural
  have along : ∀ W : PacketRegimeWitness E'.field.core, ∀ᶠ a in atTop,
      S.retention.FreeAdmitted (I'.inputAt E' S.earlier (W.point a)) →
        q.project (J.inputAt I' later (I'.inputAt E' S.earlier (W.point a))) =
          X.inputAt E C.earlier (S.retention.project (I'.inputAt E' S.earlier (W.point a))) := by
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
      C.retention.project (X.inputAt E C.earlier (S.retention.project (I'.inputAt E' S.earlier (W.point a))))
    rw [ret,Retention.compose_project,Function.comp_apply,cmp free]
  have clockR : ∀ᶠ a in atTop, (V.extend S.suffix).index a = (C.index ∘ S.index) a := by
    obtain ⟨N,late⟩ := eventually_atTop.mp tclock
    filter_upwards [eventually_ge_atTop N] with a ha
    simp only [Segment.extend_index,Function.comp_apply]
    change V.clock (J.indexAt I' later (I'.indexAt E' S.earlier a)) =
      C.clock (X.indexAt E C.earlier (S.clock (I'.indexAt E' S.earlier a)))
    rw [vclock,Function.comp_apply]
    congr 1
    apply late
    exact le_trans ha ((Endpoint.indexAt_strictMono S.earlier).id_le a)
  obtain ⟨R,ε,hε,near⟩ := Segment.cofinal_replay_cut_near C V S mapR clockR
  -- the calculation on the cut
  obtain ⟨L'',ok'',stored'',_,jac'',_⟩ :=
    R.layout_room L' okS storedS (S.hitScale ρ) pw loss ε hε near unitsS roomS jacS
  have scaleCut := R.extended_hitScale ρ
  rw [← scaleCut] at jac''
  have unitsS' : ∀ᶠ a in atTop,
      0 < (S.extend R.tail).hitScale ρ a ∧ (S.extend R.tail).hitScale ρ a ≤ 1 := by
    rw [scaleCut]
    exact R.strict.tendsto_atTop.eventually unitsS
  have atEnd'' : Pr R.D ((S.extend R.tail).outputSlot (C.outputSlot i hitsC.slots) ok''.1.slots) := by
    have moved := transfer R.strict R.cut R.points _ atEnd
    have le : E'.d ≤ R.D.d := R.tail.earlier.d_le
    have eq : (S.extend R.tail).outputSlot (C.outputSlot i hitsC.slots) ok''.1.slots =
        S.outputSlot (C.outputSlot i hitsC.slots) okS.1.slots :=
      Fin.ext ((congrArg Fin.val (Segment.extend_outputSlot_of_plain S R.tail R.plain
        (C.outputSlot i hitsC.slots) okS.1.slots le ok''.1.slots)).trans
        (R.plain.outputSlot_val (S.outputSlot (C.outputSlot i hitsC.slots) okS.1.slots) le))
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
  have wholeW : (V.extend (S.extend R.tail).suffix).noRestriction := by
    apply Segment.extend_no_restriction
    · exact Change.noRestriction_of_paired wholePairs okC.2.1
    · exact ok''.2.1
  have ins : (S.extend R.tail).retention.sameInsertion V.retention := by
    rw [ret, receipt.plain.1]
    exact insertion
  have trace := replayed_added_inputs_paired C V S.retention q pass insertion ret wholePairs
  have reads : (V.extend (S.extend R.tail).suffix).BoundaryReads :=
    Segment.composed_boundary_reads C V (S.extend R.tail) receipt.dimension ins trace stored''
  have countW : (V.extend (S.extend R.tail).suffix).retention.addedCount =
      (V.extend (S.extend R.tail).suffix).promotionCount := by
    have h₁ := L.addedCount_eq
    have h₂ := L'.addedCount_eq
    have h₃ := Retention.addedCount_size q
    have h₄ := Retention.addedCount_size S.retention
    have h₅ := Retention.addedCount_compose C.retention q
    have h₆ := okC.count
    have h₇ := ok''.count
    have h₈ := Segment.extend_promotion_count V (S.extend R.tail).suffix
    have h₉ := Segment.promotionCount_of_paired C V wholePairs
    have h₁₀ := insertion.2.2.2
    have leJ : X.n ≤ J.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
    have leK : E.n ≤ I'.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding S.retention.ordinary
    have fk₁ := C.sameFree
    have fk₂ := V.sameFree
    have same : (S.extend R.tail).suffix.promotionCount = (S.extend R.tail).promotionCount := rfl
    change V.retention.addedCount = (V.extend (S.extend R.tail).suffix).promotionCount
    rw [ret]
    omega
  -- the composed square
  let η := (S.extend R.tail).hitScale ρ
  have upper : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop,
      (fderiv ℝ (L.square ((S.extend R.tail).index t)) (L.anchor ((S.extend R.tail).index t))).IsInvertible ∧
      ‖(fderiv ℝ (L.square ((S.extend R.tail).index t)) (L.anchor ((S.extend R.tail).index t))).inverse‖ ≤
        K * (η t ^ 0)⁻¹ := by
    obtain ⟨K,hK,nearC⟩ := jacC
    refine ⟨K,hK,?_⟩
    filter_upwards [hitsS'.strict.tendsto_atTop.eventually nearC] with t h
    refine ⟨h.1,?_⟩
    have b := h.2
    simp only [pow_zero,inv_one,mul_one] at b ⊢
    exact b
  have forward : ∃ (K : ℝ) (power : ℕ), 0 < K ∧ ∀ᶠ t in atTop, ∀ y : Space (R.D.n+R.D.k),
      (∀ l, y l ≠ 0 → ∃ j : Fin E.k, l = Fin.natAdd R.D.n ((S.extend R.tail).oldFree j) ∧ j ∉ range E.oldFree) →
      ‖fderiv ℝ (fun x => E.field.ordinaryInput ((S.extend R.tail).input x)) (R.D.anchors.point t) y‖ ≤
        K * (η t ^ power)⁻¹ * ‖y‖ :=
    (S.extend R.tail).freeForward ρ
  obtain ⟨M,perm⟩ := composedLayout L L'' frees reads
  obtain ⟨_,jac⟩ := composed_jacobian (L := L) (L' := L'') (M := M) hitsC hitsS' hitsW map clock perm η
    unitsS' upper jac'' forward
  have regular := M.regular_of_jacobian hitsW wholeW validW countW jac
  have activeW : 0 < (V.extend (S.extend R.tail).suffix).shape.length := by
    have h₁ : C.shape.length = V.shape.length := LiftedReplay.shape_length_of_paired wholePairs
    have h₂ := Segment.extend_shape_length V (S.extend R.tail).suffix
    omega
  refine ⟨J,R.D,_,_,M,regular,activeW,recipeW,
    Segment.hitsOf_of_closed _ hitsW recipeW,?_,
    E'.selectedCut_keepsSlices_of_near R.strict R.cut R.points hε near⟩
  have same : (V.extend (S.extend R.tail).suffix).outputSlot i regular.1.slots =
      (S.extend R.tail).outputSlot (C.outputSlot i hitsC.slots) ok''.1.slots := Fin.ext (names i _)
  rw [same]
  exact atEnd''

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A completed unchanged structural prefix followed by a calculation which
starts on the end of the prefix itself: the calculation is appended.
Source: `05-elimination.tex:69–98,750–816`. -/
theorem plainRegular_of_plain_prefix
    {X E E' : Endpoint source} (i : Fin (X.d+1)) {p : ℕ} {C : Segment X X E}
    (receipt : InductionCases.RegularPrefixReceipt C i p) (structural : ∀ c ∈ C.changes, c.Structural)
    {S : Segment E E E'} (plainS : S.Plain) {r' : ℕ} {L' : Layout S 0 r'} (okS : L'.Regular)
    (ρ : ℕ → ℝ) (unitsS : ∀ᶠ a in atTop, 0 < S.hitScale ρ a ∧ S.hitScale ρ a ≤ 1) {loss : ℕ}
    (jacS : L'.JacobianBound id L'.anchor (S.hitScale ρ) loss)
    (Pr : ∀ D : Endpoint source, Fin (D.d+1) → Prop)
    (atEnd : Pr E' (S.outputSlot (C.outputSlot i receipt.hits.slots) okS.1.slots)) :
    ∃ (W : Segment X X E') (r'' : ℕ) (M : Layout W 0 r'') (ok : M.Regular),
      0 < W.shape.length ∧ W.retention.Closed W.clock ∧ E'.HitsOf X W.input W.index ∧
        Pr E' (W.outputSlot i ok.1.slots) := by
  let L := C.plain_layout receipt.plain receipt.dimension
  have okC : L.Regular := receipt.plain_regular structural
  have hitsC := okC.1
  have hitsS := okS.1
  have jacC : L.JacobianBound id L.anchor (fun _ => 1) 0 := receipt.jacobian
  let W := C.extend S
  have hitsW : W.Hits := hitsC.extend hitsS plainS
  have hin : W.input = C.input ∘ S.input := by
    rw [Segment.extend_input,plainS.input]
  have map : ∀ x ∈ E'.field.core.realDomain, W.input x = C.input (S.input x) := fun x _ => congrFun hin x
  have clock : W.index = C.index ∘ S.index := by
    rw [Segment.extend_index,plainS.index]
  have frees : ∀ j, W.oldFree j = S.oldFree (C.oldFree j) := fun j => Fin.ext (by rw [plainS.oldFree]; rfl)
  have valid : ∀ j c, W.changes[j]? = some c → W.validChange j c :=
    Segment.extend_valid_retested C S receipt.active okC.2.2.1 okS.2.2.1 (fun j fresh => by
      rw [plainS.1] at fresh
      exact (fresh (Retention.identity_position_mem E j)).elim)
  have recipe : W.retention.Closed W.clock := by
    change C.retention.Closed C.clock
    rw [receipt.plain.1,receipt.plain.2]
    exact .unchanged X
  have whole : W.noRestriction := Segment.extend_no_restriction C S receipt.full okS.2.1
  have reads : W.BoundaryReads := by
    intro a _ l fresh
    exfalso
    apply fresh
    change Fin.castAdd X.k l ∈ range C.retention.position
    rw [receipt.plain.1]
    exact Retention.identity_position_mem X _
  have count : W.retention.addedCount = W.promotionCount := by
    have h₁ := L.addedCount_eq
    have h₂ := L'.addedCount_eq
    have h₃ := Retention.addedCount_size S.retention
    have h₄ := okC.count
    have h₅ := okS.count
    have h₆ := Segment.extend_promotion_count C S
    change C.retention.addedCount = (C.extend S).promotionCount
    omega
  let η := S.hitScale ρ
  have upper : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop,
      (fderiv ℝ (L.square (S.index t)) (L.anchor (S.index t))).IsInvertible ∧
      ‖(fderiv ℝ (L.square (S.index t)) (L.anchor (S.index t))).inverse‖ ≤ K * (η t ^ 0)⁻¹ := by
    obtain ⟨K,hK,nearC⟩ := jacC
    refine ⟨K,hK,?_⟩
    filter_upwards [hitsS.strict.tendsto_atTop.eventually nearC] with t h
    refine ⟨h.1,?_⟩
    have b := h.2
    simp only [pow_zero,inv_one,mul_one] at b ⊢
    exact b
  obtain ⟨M,perm⟩ := composedLayout L L' frees reads
  obtain ⟨_,jac⟩ := composed_jacobian (L := L) (L' := L') (M := M) hitsC hitsS hitsW map clock perm η
    unitsS upper jacS (S.freeForward ρ)
  have regular := M.regular_of_jacobian hitsW whole valid count jac
  refine ⟨W,_,M,regular,lt_of_lt_of_le receipt.active (Segment.extend_shape_length C S),recipe,
    Segment.hitsOf_of_closed _ hitsW recipe,?_⟩
  have same : W.outputSlot i regular.1.slots = S.outputSlot (C.outputSlot i hitsC.slots) hitsS.slots :=
    Segment.extend_outputSlot_of_plain C S plainS i hitsC.slots hitsS.slots regular.1.slots
  rw [same]
  exact atEnd

/-- A completed unchanged structural prefix followed by a calculation on a
closed start of its end which stores its start: the composed calculation is
regular and closed, and hits the original chart with the original root maps.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:69–98,233–269,750–816`. -/
theorem closedRegular_of_plain_prefix_closed
    {X E I' E' : Endpoint source} (i : Fin (X.d+1)) {p : ℕ} {C : Segment X X E}
    (receipt : InductionCases.RegularPrefixReceipt C i p) (structural : ∀ c ∈ C.changes, c.Structural)
    {S : Segment E I' E'} {r' : ℕ} {L' : Layout S 0 r'} (okS : L'.Regular) (storedS : S.StoredStart)
    (recipe : S.retention.Closed S.clock)
    (ρ : ℕ → ℝ) (unitsS : ∀ᶠ a in atTop, 0 < S.hitScale ρ a ∧ S.hitScale ρ a ≤ 1) {pw loss : ℕ}
    (roomS : RoomIn E'.anchors.point (S.hitScale ρ) pw (frozenSlice S.oldFree E'.anchors.point)
      E'.field.core.realDomain)
    (jacS : L'.JacobianBound id L'.anchor (S.hitScale ρ) loss)
    (Pr : ∀ D : Endpoint source, Fin (D.d+1) → Prop)
    (transfer : ∀ {D : Endpoint source} {s : ℕ → ℕ} (hs : StrictMono s) {U : Set (Space D.n)}
      {V : Set (Space D.k)} (cut : Stage.cuttable D.slots U V)
      (points : ∀ a, D.anchors.point (s a) ∈ productSet U V) (j : Fin (D.d+1)),
      Pr D j → Pr (D.selectedCut hs cut points).endpoint j)
    (atEnd : Pr E' (S.outputSlot (C.outputSlot i receipt.hits.slots) okS.1.slots)) :
    ∃ (J D : Endpoint source) (W : Segment X J D) (r'' : ℕ) (M : Layout W 0 r'') (ok : M.Regular),
      0 < W.shape.length ∧ W.retention.Closed W.clock ∧ D.HitsOf X W.input W.index ∧
        Pr D (W.outputSlot i ok.1.slots) ∧
        (E'.history.chain.cutsKeepSlices → D.history.chain.cutsKeepSlices) := by
  rcases recipe.unchanged_or_stage with ⟨same,hp,hs⟩ | ⟨here,closedPairs⟩
  · subst same
    obtain ⟨W,r'',M,ok,active,closed,roots,endOfPrefix⟩ :=
      plainRegular_of_plain_prefix i receipt structural ⟨eq_of_heq hp,hs⟩ okS ρ unitsS jacS Pr atEnd
    exact ⟨X,E',W,r'',M,ok,active,closed,roots,endOfPrefix,id⟩
  · exact closedRegular_of_plain_prefix i receipt structural okS storedS ρ unitsS roomS jacS here closedPairs
      Pr transfer atEnd

#print axioms Retention.ReplayedAlong.admission_structural
#print axioms InductionCases.RegularPrefixReceipt.plain_regular
#print axioms closedRegular_of_plain_prefix
#print axioms plainRegular_of_plain_prefix
#print axioms closedRegular_of_plain_prefix_closed

end Hilbert16.CleanRoom
