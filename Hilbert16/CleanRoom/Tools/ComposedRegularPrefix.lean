import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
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
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.BoundedPlainVisibleComposition
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedHits
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedReaders
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.ComposedHits
import Hilbert16.CleanRoom.Tools.ComposedLayout
import Hilbert16.CleanRoom.Tools.ComposedSquare
import Hilbert16.CleanRoom.Tools.ExactReplayCut
import Hilbert16.CleanRoom.Tools.ExactReplayCutNear
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiteralSlots
import Hilbert16.CleanRoom.Tools.ReplayedAdmission
import Hilbert16.CleanRoom.Tools.ResponseCutLayout
import Hilbert16.CleanRoom.Tools.ResponseOnCut
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.SegmentFreeForward
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StoredRecordReads
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.VisibleChartAssembly
import Hilbert16.CleanRoom.Tools.VisibleComposedSegment
/-! # A completed prefix followed by a completed calculation on a closed start

The composition of `composedPrefix_of_retested_response` without a visible
scale: the prefix has a uniform inverse Jacobian at its hits, the calculation
has its inverse Jacobian and its room in its own scale. The prefix is replayed
on the matching closed start of its start, the calculation follows, and a
selected product cut of the final chart makes the composed input map that of
the prefix after the calculation. The composed calculation is regular, hits the
original chart with the original root maps, and keeps every property of the
final output slot which survives selected cuts.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:69–98,233–269,413–435,750–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A completed calculation in its own scale on a closed start of the end of a
completed prefix with a uniform inverse Jacobian: the composed calculation is
regular and closed, and hits the original chart with the original root maps.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:69–98,233–269,413–435,750–816`. -/
theorem composedRegular_of_retested_response (calculus : Packages.FormulaPacketClosure source)
    (solved : SolvedRoomCofinal source) (backgrounds : ReplayBackgroundsAlong source)
    {X I E I' E' : Endpoint source} (i : Fin (X.d+1)) {C : Segment X I E} {r : ℕ} {L : Layout C 0 r}
    (okC : L.Regular) (recipeC : C.retention.Closed C.clock)
    (storesC : C.StoresRecords) (active : 0 < C.shape.length)
    (jacC : L.JacobianBound id L.anchor (fun _ => 1) 0)
    {S : Segment E I' E'} {r' : ℕ} {L' : Layout S 0 r'} (okS : L'.Regular)
    (quietS : S.retention.NoQuietStores) (storesS : S.StoresRecords)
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
    (atEnd : Pr E' (S.outputSlot (C.outputSlot i okC.1.slots) okS.1.slots)) :
    ∃ (J D : Endpoint source) (W : Segment X J D) (r'' : ℕ) (M : Layout W 0 r'') (ok : M.Regular),
      0 < W.shape.length ∧ W.retention.Closed W.clock ∧ D.HitsOf X W.input W.index ∧
        Pr D (W.outputSlot i ok.1.slots) := by
  have hitsC := okC.1
  have hitsS := okS.1
  have validC := okC.2.2.1
  have pass : S.retention.Passive := here.2.1
  have quietFree := quietS.quietStoresFree
  obtain ⟨J,later,q,t,qclosed,_,insertion,slots,tclock,maps,qquiet,replay⟩ :=
    Retention.Closed.replayed_blocks here closedPairs C
  have compStart : (C.retention.compose q).Closed (C.clock ∘ t) :=
    Retention.Closed.compose_closed solved recipeC qclosed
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
  -- the calculation on the cut
  obtain ⟨L'',ok'',stores'',_,jac'',_⟩ :=
    R.layout_room_added L' okS storesS _ _ _ ε hε near unitsS roomS jacS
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
  have storesW := composed_storesRecords_along C V (S.extend R.tail) q rep pass insertion ret
    storesC stores''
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
  obtain ⟨M,perm⟩ := composedLayout L L'' frees storesW.boundaryReads
  obtain ⟨_,jac⟩ := composed_jacobian (L := L) (L' := L'') (M := M) hitsC hitsS' hitsW map clock perm η
    unitsS' upper jac'' forward
  have regular := M.regular_of_jacobian hitsW wholeW validW countW jac
  have activeW : 0 < (V.extend (S.extend R.tail).suffix).shape.length := by
    have h₁ : C.shape.length = V.shape.length := LiftedReplay.shape_length_of_paired wholePairs
    have h₂ := Segment.extend_shape_length V (S.extend R.tail).suffix
    omega
  refine ⟨J,R.D,_,_,M,regular,activeW,recipeW,
    Segment.hitsOf_of_closed _ hitsW recipeW,?_⟩
  have same : (V.extend (S.extend R.tail).suffix).outputSlot i regular.1.slots =
      (S.extend R.tail).outputSlot (C.outputSlot i hitsC.slots) ok''.1.slots := Fin.ext (names i _)
  rw [same]
  exact atEnd''

#print axioms composedRegular_of_retested_response

end Hilbert16.CleanRoom
