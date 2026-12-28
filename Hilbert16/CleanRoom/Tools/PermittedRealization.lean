import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FloorEmbedding
import Hilbert16.CleanRoom.FloorRoom
import Hilbert16.CleanRoom.FloorSamples
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RowScales
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.BlockRoom
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CorrectedAtSelection
import Hilbert16.CleanRoom.Tools.FirstChartRoom
import Hilbert16.CleanRoom.Tools.MatchedSignedChart
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.PlanRealization
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.ReferenceChartFamily
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RetestedStartTail
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A permitted floor plan realized on an admitted closed chart

The old history is replayed from the selected primitive chart of a
permitted plan. The replay keeps the old scalar names and stores no other
name, so it is admitted; it is a closed start in pairing form of either
strength. Read on the extension of the plan, its anchors are the reference
points of the plan, its scales are the plan's scales, and the width of the
plan is regular on it with the value of the plan at the anchors.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239,593–605,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A retention which keeps the number of scalar names stores no new name, so
its extra stores are vacuously stores of widths. -/
theorem Retention.extraStoresWidths_of_count {E J : Endpoint source} (p : Retention E J)
    (count : E.d = J.d) : p.ExtraStoresWidths := by
  intro c hc d n m k f hf fresh
  exfalso
  apply fresh
  have le := J.store_arity_le hc hf
  have onto : Function.Surjective p.slot :=
    ((Fintype.bijective_iff_injective_and_card p.slot).mpr ⟨p.slot.injective, by simp [count]⟩).2
  obtain ⟨x, hx⟩ := onto ⟨d, by omega⟩
  exact ⟨x, congrArg Fin.val hx⟩

namespace FloorPlan

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reference point, scales and realized width of a chart on the
extension of a plan follow from its exact old hits, its comparison along
the old stage and the added input readings. -/
theorem chart_values_of_stage {I : Endpoint source} {R : FloorPlan I} {r : ℕ → ℕ} {U : Type}
    {Y : Fin (I.d+1) → RealPacketField U R.extension.signature R.extension.ordinaryCount
      R.extension.flag.ordinaryLimit}
    {B : PacketRegimeWitness (Y 0).core} {H : StageHistory source Y B} {p : Retention I H.endpoint}
    (hr : StrictMono r) (stage : p.SameStage (R.extension.subsequence ∘ r))
    (node : p.node = R.extension.oldNode) (free : p.free = R.free) (ord : p.ordinary = R.extension.retainedOrdinary)
    (added : R.addedRows (Y 0).core)
    (small : ∀ᶠ a in atTop, ∀ j, j ∉ range p.ordinary →
      B.point a (Fin.castAdd R.extension.freeCount j) = R.extension.flag.ordinary (r a) j)
    (large : ∀ᶠ a in atTop, ∀ j, j ∉ range p.free →
      B.point a (Fin.natAdd R.extension.ordinaryCount j) = R.extension.flag.sequence.scale (r a) (R.extension.signature.freeNode j)) :
    (∀ᶠ a in atTop, B.point a = Refinement.point R.extension (r a)) ∧
    (∀ᶠ a in atTop, B.flag.scale a = R.extension.flag.sequence.scale (r a)) ∧
    R.width.Regular H.endpoint ∧
    ∀ᶠ a in atTop, R.width.current H.endpoint (B.point a) = R.value (r a) := by
  have point : ∀ᶠ a in atTop, B.point a = Refinement.point R.extension (r a) := by
    filter_upwards [stage.2.1,small,large] with a hit bounded unbounded
    exact point_eq free ord a (r a) hit bounded unbounded
  have old : ∀ᶠ a in atTop, ∀ i : Fin I.m,
      B.flag.scale a (R.extension.oldNode i) = R.extension.flag.sequence.scale (r a) (R.extension.oldNode i) := by
    filter_upwards [stage.2.1,stage.germs] with a hit same
    exact scale_eq node a (r a) hit same.self_of_nhds
  have scales : ∀ᶠ a in atTop, B.flag.scale a = R.extension.flag.sequence.scale (r a) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (point.and old)
    let t (a : ℕ) := a+N
    have ht : StrictMono t := fun _ _ hab => Nat.add_lt_add_right hab _
    have tail := added_scales (hr.comp ht) (reindex B t ht) added
      (fun a => (hN (t a) (Nat.le_add_left N a)).1)
      (Eventually.of_forall fun a => (hN (t a) (Nat.le_add_left N a)).2)
    obtain ⟨M,hM⟩ := eventually_atTop.mp tail
    refine eventually_atTop.mpr ⟨M+N,fun a ha => ?_⟩
    have eq := hM (a-N) (by omega)
    have back : t (a-N) = a := by
      change a-N+N=a
      omega
    change B.flag.scale (t (a-N)) = R.extension.flag.sequence.scale (r (t (a-N))) at eq
    rwa [back] at eq
  have reg := Width.regular_of_log H.endpoint R.width (R.width_logRemainder H)
  refine ⟨point,scales,reg,?_⟩
  filter_upwards [point,scales] with a hpoint hscale
  exact R.current_value H a (r a) hpoint hscale

private theorem endRow_cast {E : Endpoint source} {a b : ℕ} (h : a = b) {i : ℕ}
    (row : ∃ f : Space b → ℝ, AnalyticAt ℝ f 0 ∧ EndRow E b f i) :
    ∃ f : Space a → ℝ, AnalyticAt ℝ f 0 ∧ EndRow E a f i := by
  subst h
  exact row

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A permitted plan is realized on a chart on its extension: the old history
replayed from the selected primitive chart of the plan. The chart is admitted on
the clock of the block, it is a closed start in pairing form of either strength,
its anchors are the reference points of the plan, the width of the plan is
regular on it with the value of the plan at the anchors, and it has a power room
in the value of the plan with all retained free inputs fixed. Its operations end
with a restriction followed only by selections when those of the block start do.
The comparison carries the named replay data of its start against the selected
primitive chart, with the corrections of the block on the same clocks, so a
suffix of the block, adjustments included, replays on it. -/
theorem Permitted.realized_named (calculus : Packages.FormulaPacketClosure source)
    (arrays : PureSelectedGraphArrays source) {X I V : Endpoint source} {R : FloorPlan I}
    {B : Segment X I V} {centers : List (ActiveCenter source)} (allowed : R.Permitted B centers)
    (lim : Tendsto R.value atTop (𝓝 0)) :
    ∃ (U : Type) (Y : Fin (I.d+1) → RealPacketField U R.extension.signature R.extension.ordinaryCount
        R.extension.flag.ordinaryLimit) (D : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y D)
      (p : Retention I H.endpoint) (r z : ℕ → ℕ), StrictMono r ∧ StrictMono z ∧
      (∀ a, R.extension.subsequence (r a) = I.indexAt V B.earlier (z a)) ∧
      p.node = R.extension.oldNode ∧ p.free = R.free ∧ p.ordinary = R.extension.retainedOrdinary ∧
      p.Admitted (I.indexAt V B.earlier ∘ z) ∧
      (∀ strict : Bool, p.ClosedThrough (I.indexAt V B.earlier ∘ z) strict) ∧
      (∀ strict : Bool, p.ClosedThroughFront (I.indexAt V B.earlier ∘ z) strict) ∧
      (Instruction.SelectTail I.instructions → Instruction.SelectTail H.endpoint.instructions) ∧
      R.PrimitiveRowsAtStart H.endpoint ∧
      (∀ᶠ a in atTop, D.point a = Refinement.point R.extension (r a)) ∧
      (∀ᶠ a in atTop, D.flag.scale a = R.extension.flag.sequence.scale (r a)) ∧
      R.width.Regular H.endpoint ∧
      (∀ᶠ a in atTop, R.width.current H.endpoint (D.point a) = R.value (r a)) ∧
      (∃ pw : ℕ, 1 ≤ pw ∧ RoomIn D.point (R.value ∘ r) pw (frozenSlice p.free D.point)
        H.endpoint.field.core.realDomain) ∧
      ∃ (J : Endpoint source) (u : ℕ → ℕ) (g : Retention V.first J), H.endpoint.first = J ∧
        p.sameInsertion g ∧ p.NamedReplayData J (I.indexAt V B.earlier ∘ z) u ∧
        FloorPlan.correctedAt (V := V) g z u := by
  obtain ⟨U₀,N₀,d₀,c₀,Z₀,D₀,H₀,g,s₀,size,prim,node,free,rows,u,v,t,hu,hv,ht,_,points,corrected,addedR⟩ := allowed
  let vI := I.indexAt V B.earlier ∘ v
  have hvI : StrictMono vI := (Endpoint.indexAt_strictMono B.earlier).comp hv
  let g' : Retention I.first H₀.endpoint := B.earlier.first_eq.symm ▸ g
  have prim' : g'.Primitive s₀ := Retention.primitive_transport_first B.earlier.first_eq.symm g prim
  have corrected' : FloorPlan.correctedAt (V := I) g' vI t := FloorPlan.correctedAt_prefix B.earlier g corrected
  have tick : ∀ a, H₀.endpoint.index (t a) = I.index (vI a) := fun a =>
    (points a).2.2.1.trans (congrFun B.earlier.index_eq (v a))
  obtain ⟨w₁,hw₁,first₁,front₁,records₁,match₁,data₁⟩ := prim'.firstReplay ht tick
  have sizeI : N₀ - I.first.n = R.extension.ordinaryCount - I.n := by
    rw [B.earlier.first_eq]
    exact size
  have rowsAt : ∀ i : Fin R.extension.scaleCount, i ∉ range g'.node →
      ∃ f : Space (N₀ - I.first.n) → ℝ, AnalyticAt ℝ f 0 ∧ EndRow H₀.endpoint (N₀ - I.first.n) f i.val := by
    intro i hi
    have fresh : i ∉ range R.extension.oldNode := by
      have hm : I.first.m = I.m :=
        congrArg (fun q : Σ (m : ℕ) (k : ℕ), FlagSignature m k => q.1) I.first_frame
      have gen : ∀ {X' : Endpoint source} (e : V.first = X'),
          HEq (e ▸ g : Retention X' H₀.endpoint).node g.node := by
        intro X' e
        subst e
        rfl
      have same : range g'.node = range R.extension.oldNode :=
        heq_range hm ((gen B.earlier.first_eq.symm).trans node)
      rwa [same] at hi
    by_cases dep : i ∈ range R.extension.signature.freeNode
    · refine ⟨fun _ => 0, analyticAt_const, fun l hl ndep => (ndep ?_).elim⟩
      obtain rfl : l = i := Fin.ext hl
      exact dep
    · obtain ⟨f, an, _, gr, _, agree, actual, _⟩ := rows i fresh dep
      refine endRow_cast sizeI ⟨f, an, fun l hl _ => ?_⟩
      obtain rfl : l = i := Fin.ext hl
      refine ⟨size ▸ Nat.sub_le N₀ V.first.n, fun W => ?_⟩
      filter_upwards [W.ordinary_converges.eventually agree] with a ha
      exact (actual _ (W.admissible a)).trans ha
  obtain ⟨Tg,mg,kg,ng,dg,Fg,bg,Yg,Bg,Hg,first',out,w₂,ins,data,closed,closedFront,selTail⟩ :=
    retested_start_through_tail calculus arrays (E := I) (g'.selectRefined (ht.comp hw₁)) (hvI.comp hw₁)
      first₁ front₁ records₁ match₁ data₁ g' ⟨HEq.rfl, HEq.rfl, prim'.2.2.1, rfl⟩ (corrected'.select hw₁) rowsAt
  have hw₂ : StrictMono w₂ := fun a c hac => (hvI.comp hw₁).lt_iff_lt.mp (data.stage.1 hac)
  have frame := Hg.endpoint.first_frame
  rw [first'] at frame
  change (⟨R.extension.scaleCount,R.extension.freeCount,R.extension.signature⟩ :
    Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨mg,kg,Fg⟩ at frame
  cases frame
  have count : I.d = dg := (closed true).2.2 rfl
  subst count
  have ins' : out.sameInsertion g := (Retention.sameInsertion_transport_first B.earlier.first_eq.symm g out).mp ins
  have shape : ng = R.extension.ordinaryCount := R.passive_limit out (ins'.2.2.2.symm.trans size)
  subst shape
  obtain ⟨ord,limit⟩ := R.same_ordinary Hg out data.passive
  subst limit
  have qnode : out.node = R.extension.oldNode := eq_of_heq (ins'.1.symm.trans node)
  have qfree : out.free = R.free := eq_of_heq (ins'.2.1.symm.trans free)
  let r := u ∘ w₁ ∘ w₂
  let z := v ∘ w₁ ∘ w₂
  have hr : StrictMono r := hu.comp (hw₁.comp hw₂)
  have hz : StrictMono z := hv.comp (hw₁.comp hw₂)
  have clockRel : ∀ a, R.extension.subsequence (r a) = I.indexAt V B.earlier (z a) :=
    fun a => (points (w₁ (w₂ a))).2.1
  have adm : out.Admitted (I.indexAt V B.earlier ∘ z) := by
    refine ⟨⟨data.passive, data.stage, data.room, data.background, data.steps, data.hits, ?_⟩,
      out.extraStoresWidths_of_count rfl, data.cuts, Hg.endpoint.firstSlice⟩
    rw [first']
    exact ⟨g', s₀, prim', ins⟩
  have size' : N₀ - I.first.n = R.extension.ordinaryCount - I.n := by
    rw [B.earlier.first_eq]
    exact size
  have primitiveRows : R.PrimitiveRowsAtStart Hg.endpoint := ⟨U₀,N₀,d₀,c₀,Z₀,D₀,H₀,first',size',rows⟩
  have addedRows := R.addedRows_of_primitive_start Hg out qnode adm.starts primitiveRows
  have stage : out.SameStage (R.extension.subsequence ∘ r) := by
    have eq : R.extension.subsequence ∘ r = I.indexAt V B.earlier ∘ z := funext clockRel
    rw [eq]
    exact adm.toReplays.stage
  have hk : V.first.k = I.k := (congrArg Endpoint.k B.earlier.first_eq).symm.trans I.first_k
  have small' : ∀ᶠ a in atTop, ∀ j, j ∉ range out.ordinary →
      Bg.point a (Fin.castAdd R.extension.freeCount j) = R.extension.flag.ordinary (r a) j := by
    apply Eventually.of_forall
    intro a j fresh
    have lt := (added_val data.passive j).mp fresh
    have lt' : j.val < N₀ - V.first.n := by rw [size]; exact lt
    let l : Fin N₀ := ⟨j.val, lt'.trans_le (Nat.sub_le _ _)⟩
    exact ((data.added a).2.1 j l rfl fresh).trans
      ((points (w₁ (w₂ a))).2.2.2.1 l ((added_val prim.2.2.1 l).mpr lt') j rfl)
  have large' : ∀ᶠ a in atTop, ∀ j, j ∉ range out.free →
      Bg.point a (Fin.natAdd R.extension.ordinaryCount j) =
        R.extension.flag.sequence.scale (r a) (R.extension.signature.freeNode j) := by
    apply Eventually.of_forall
    intro a j fresh
    refine ((data.added a).2.2 j j rfl fresh).trans ((points (w₁ (w₂ a))).2.2.2.2 j ?_)
    rwa [heq_range hk ins'.2.1]
  obtain ⟨point,scales,reg,width⟩ := chart_values_of_stage hr stage qnode qfree ord addedRows small' large'
  have room : ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn Bg.point (R.value ∘ r) pw (frozenSlice out.free Bg.point)
      Hg.endpoint.field.core.realDomain := by
    obtain ⟨ε, hε, near⟩ := out.room_near_anchors first' rfl data.cuts
    obtain ⟨pw, c, one, pos, inside⟩ := addedR.along (hw₁.comp hw₂)
    have tiny : Tendsto (fun a => c * R.value (r a) ^ pw) atTop (𝓝 0) := by
      have h := ((lim.comp hr.tendsto_atTop).pow pw).const_mul c
      rw [zero_pow (show pw ≠ 0 by omega), mul_zero] at h
      exact h
    refine ⟨pw, one, c, pos, ?_⟩
    filter_upwards [near, inside, point, tiny.eventually (gt_mem_nhds hε)] with a hnear ha hpoint size x hx
    have dx : dist x (Bg.point a) < c * R.value (r a) ^ pw := hx.1
    have eq : (fun j => R.extension.flag.sequence.scale (r a) (R.extension.signature.freeNode j)) =
        packetFreeInput (n := R.extension.ordinaryCount) (k := R.extension.freeCount) (Bg.point a) := by
      rw [hpoint]
      exact funext fun j => (Fin.append_right (R.extension.flag.ordinary (r a))
        (fun l => R.extension.flag.sequence.scale (r a) (R.extension.signature.freeNode l)) j).symm
    apply hnear x (dx.trans size)
    · change packetFreeInput (n := R.extension.ordinaryCount) (k := R.extension.freeCount) x ∈ (Z₀ 0).core.freeDomain
      apply ha
      · have d : dist (packetFreeInput (n := R.extension.ordinaryCount) (k := R.extension.freeCount) x)
            (packetFreeInput (n := R.extension.ordinaryCount) (k := R.extension.freeCount) (Bg.point a)) ≤
            dist x (Bg.point a) :=
          (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.natAdd _ j)
        rw [← eq] at d
        exact d.trans_lt dx
      · intro j
        rw [← qfree]
        exact (hx.2 j).trans (congrFun eq (out.free j)).symm
    · unfold Retention.FreeAdmitted
      have read (y : Space (R.extension.ordinaryCount + R.extension.freeCount)) :
          I.field.freeInput (out.project y) = Hg.endpoint.field.freeInput y ∘ out.free := by
        funext j
        simp [Retention.project,RealPacketField.freeInput,Function.comp_apply]
      have frozen : Hg.endpoint.field.freeInput x ∘ out.free = Hg.endpoint.field.freeInput (Bg.point a) ∘ out.free :=
        funext fun j => hx.2 j
      rw [read, frozen, ← read]
      change I.field.freeInput (out.project (Hg.endpoint.anchors.point a)) ∈ _
      rw [data.hits a]
      exact ((I.field.core.real_domain_product _).mp (I.anchors.admissible _)).2
  exact ⟨Tg,Yg,Bg,Hg,out,r,z,hr,hz,clockRel,qnode,qfree,ord,adm,closed,closedFront,selTail,primitiveRows,point,scales,reg,width,room,
    H₀.endpoint,t ∘ w₁ ∘ w₂,g,first',ins',data,corrected.select (hw₁.comp hw₂)⟩

/-- A permitted plan is realized on a chart on its extension: the old history
replayed from the selected primitive chart of the plan. The chart is admitted on
the clock of the block, it is a closed start in pairing form of either strength,
its anchors are the reference points of the plan, the width of the plan is
regular on it with the value of the plan at the anchors, and it has a power room
in the value of the plan with all retained free inputs fixed. Its operations end
with a restriction followed only by selections when those of the block start do. -/
theorem Permitted.realized (calculus : Packages.FormulaPacketClosure source)
    (arrays : PureSelectedGraphArrays source) {X I V : Endpoint source} {R : FloorPlan I}
    {B : Segment X I V} {centers : List (ActiveCenter source)} (allowed : R.Permitted B centers)
    (lim : Tendsto R.value atTop (𝓝 0)) :
    ∃ (U : Type) (Y : Fin (I.d+1) → RealPacketField U R.extension.signature R.extension.ordinaryCount
        R.extension.flag.ordinaryLimit) (D : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y D)
      (p : Retention I H.endpoint) (r z : ℕ → ℕ), StrictMono r ∧ StrictMono z ∧
      (∀ a, R.extension.subsequence (r a) = I.indexAt V B.earlier (z a)) ∧
      p.node = R.extension.oldNode ∧ p.free = R.free ∧ p.ordinary = R.extension.retainedOrdinary ∧
      p.Admitted (I.indexAt V B.earlier ∘ z) ∧
      (∀ strict : Bool, p.ClosedThrough (I.indexAt V B.earlier ∘ z) strict) ∧
      (Instruction.SelectTail I.instructions → Instruction.SelectTail H.endpoint.instructions) ∧
      R.PrimitiveRowsAtStart H.endpoint ∧
      (∀ᶠ a in atTop, D.point a = Refinement.point R.extension (r a)) ∧
      (∀ᶠ a in atTop, D.flag.scale a = R.extension.flag.sequence.scale (r a)) ∧
      R.width.Regular H.endpoint ∧
      (∀ᶠ a in atTop, R.width.current H.endpoint (D.point a) = R.value (r a)) ∧
      ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn D.point (R.value ∘ r) pw (frozenSlice p.free D.point)
        H.endpoint.field.core.realDomain := by
  obtain ⟨U,Y,D,H,p,r,z,hr,hz,clockRel,node,free,ord,adm,closed,_,selTail,rows,point,scales,reg,width,room,_⟩ :=
    allowed.realized_named calculus arrays lim
  exact ⟨U,Y,D,H,p,r,z,hr,hz,clockRel,node,free,ord,adm,closed,selTail,rows,point,scales,reg,width,room⟩

end FloorPlan

#print axioms Retention.extraStoresWidths_of_count
#print axioms FloorPlan.chart_values_of_stage
#print axioms FloorPlan.Permitted.realized_named
#print axioms FloorPlan.Permitted.realized

end Hilbert16.CleanRoom
