import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InsertionIndex
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreExtend
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.BlockRoom
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.ClosedChainSensitivity
import Hilbert16.CleanRoom.Tools.ClosedCount
import Hilbert16.CleanRoom.Tools.ClosedMatchedPrefix
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedReplayCut
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedSteps
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.ComposedRecords
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectPromotionCharges
import Hilbert16.CleanRoom.Tools.DirectPromotionUnit
import Hilbert16.CleanRoom.Tools.FrontStartRoom
import Hilbert16.CleanRoom.Tools.MatchedCutWidth
import Hilbert16.CleanRoom.Tools.MatchedPromotionBlock
import Hilbert16.CleanRoom.Tools.MatchedSignedChart
import Hilbert16.CleanRoom.Tools.MemberStartRoom
import Hilbert16.CleanRoom.Tools.PromoteLastMatched
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomTransport
import Hilbert16.CleanRoom.Tools.UnboundedAxisRead
import Hilbert16.CleanRoom.Tools.UncorrectedFreeAnchors
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The order-one visible exit on a closed stage

The selected signed width of the normalized scalar is realized on a closed stage
of the end of the completed regular block. The block is replayed on a closed
start, the stage chart is cut to a selected product room on which the replay
reads the block exactly, and the last coordinate is promoted.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–175,233–269,627–635,687–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X W : Endpoint source}

namespace Segment

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected signed width realized on a closed stage of the end of the
completed block: the block is replayed on a closed start, the stage is cut to a
selected product room, and the promotion of the last coordinate gives a
full-dimensional exact member with an output unit and power room at the size of
the original distinguished scalar. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:100–175,233–269,627–635,687–729`. -/
theorem closed_promotion_block (calculus : Packages.FormulaPacketClosure source)
    (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (l : ℕ) (dim : W.n = l+1) (same : W.n = X.n) (base : W.b = 0)
    (read : ∀ x ∈ W.field.core.realDomain, X.history.value (X.division i nz) (B.input x) =
      x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (R : FloorPlan W) (one : R.OneResidual) (chain : R.ChainShape) (sign : Bool)
    (signed : ∀ a, R.value a * lateralSign sign =
      W.anchors.point (R.extension.subsequence a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    {Tag : Type} {Y : Fin (W.d+1) → RealPacketField Tag R.extension.signature R.extension.ordinaryCount
      R.extension.flag.ordinaryLimit} {Dw : PacketRegimeWitness (Y 0).core} (G : StageHistory source Y Dw)
    (p : Retention W G.endpoint) (r z : ℕ → ℕ) (clockRel : ∀ a, R.extension.subsequence (r a) = z a)
    (node : p.node = R.extension.oldNode) (free : p.free = R.free)
    (ordinary : p.ordinary = R.extension.retainedOrdinary)
    (through : p.ClosedThrough z true) (primitiveRows : R.PrimitiveRowsAtStart G.endpoint)
    (regular : R.width.Regular G.endpoint)
    (width : ∀ᶠ a in atTop, R.width.current G.endpoint (Dw.point a) = R.value (r a))
    (pw : ℕ) (hpw : 1 ≤ pw)
    (room : RoomIn Dw.point (R.value ∘ r) pw (frozenSlice p.free Dw.point) G.endpoint.field.core.realDomain)
    (adm : p.Admitted z) (hr : StrictMono r) (vanish : Tendsto R.value atTop (𝓝 0))
    (uncut : ∀ q ∈ W.instructions.drop X.instructions.length, q.noCut)
    (noAdjust : Instruction.adjust ∉ B.changes.flatMap Change.instructions) :
    ∃ (J K E : Endpoint source) (C : Segment X J K) (S : Segment K K E)
      (p : Retention W K) (w : StageWidth K) (l' : ℕ) (dim' : K.n = l'+1)
      (c : Space l') (q : Promotion l' K.m K.k) (pw : ℕ),
      let Q := C.extend S
      let ρ := fun a => min 1 |X.samples i (Q.clock a)|
      ∃ (hQ : Q.Hits), C.Hits ∧ S.Plain ∧ S.Hits ∧
        (∀ v ∈ C.changes, v.Structural) ∧ 0 < C.shape.length ∧
        p.sameInsertion C.retention ∧ p.Passive ∧ K.n+K.k = W.n+W.k+1 ∧
        C.literalFactors = B.literalFactors.map (Hilbert16.FlagSequences.extendScaleCoefficient C.retention.node) ∧
        (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
        S.changes = [.promotion (K.d+1) c q none] ∧
        Fin.cast (by rw [dim']) q.directSlot ∉ range p.position ∧
        E.n = l' ∧ E.n+E.k = X.n+X.k ∧ w.Regular K ∧ w.logRemainder K ∧
        q.sign = sign ∧ q.exponent = w.exponent ∧
        (∃ v : ℕ → ℕ, StrictMono v ∧ ∀ a, p.project (K.anchors.point a) = W.anchors.point (v a)) ∧
        (∀ x ∈ K.field.core.realDomain, C.input x = B.input (p.project x)) ∧
        (∀ x ∈ E.field.core.realDomain, S.input x (Fin.castAdd K.k (Fin.cast dim'.symm (Fin.last l'))) =
          w.current K (S.input x) * lateralSign sign) ∧
        (∀ x ∈ E.field.core.realDomain, X.history.value (X.division i nz) (Q.input x) =
          w.current K (S.input x) * lateralSign sign) ∧
        MapsTo p.project K.field.core.realDomain W.field.core.realDomain ∧
        (∀ᶠ a in atTop,
          w.current K (S.input (E.anchors.point a)) / 2 ≤
            |fderiv ℝ (w.current K) (S.input (E.anchors.point a)) (Pi.single (Fin.cast (by rw [dim']) q.directSlot) 1)|) ∧
        (∀ᶠ a in atTop, Q.hitScale ρ a ≤ w.current K (S.input (E.anchors.point a))) ∧
        E.UnitAt (Q.outputSlot i hQ.slots) ∧ 1 ≤ pw ∧
        Tendsto (Q.hitScale ρ) atTop (𝓝 0) ∧
        (∀ᶠ a in atTop, 0 < Q.hitScale ρ a ∧ Q.hitScale ρ a ≤ 1) ∧
        RoomIn E.anchors.point (Q.hitScale ρ) pw (frozenSlice Q.oldFree E.anchors.point)
          E.field.core.realDomain ∧
        C.retention.Closed C.clock ∧ C.retention.NoQuietStores ∧ Q.KeepsRoom ρ ∧ Q.StoresRecords ∧
        Q.retention.StartRoomAlong (J.indexAt E Q.earlier) (fun a => min 1 |X.samples i (Q.index a)|) := by
  -- the closed realization of the plan
  let K := G.endpoint
  let w : StageWidth K := R.width
  have here : p.FrontStage z := through.1
  have pairs : Retention.ClosedPairs p z true true W.path K.path := through.2.1.allow_last
  have countWK : W.d = K.d := through.2.2 rfl
  have pquiet : p.NoQuietStores := p.noQuietStores_of_count countWK
  have starts : p.Starts z := (show p.Closed z from .stage here pairs).starts
  have log : w.logRemainder K := R.width_logRemainder G
  have oneK : K.n+K.k = W.n+W.k+1 := one
  have card : W.n ≤ K.n := by
    have bound := Fintype.card_le_of_injective p.ordinary p.ordinary.injective
    rw [Fintype.card_fin,Fintype.card_fin] at bound
    exact bound
  obtain ⟨l',dim'⟩ : ∃ l', K.n = l'+1 := ⟨K.n-1,by omega⟩
  have lastK := here.2.1.last_coordinate l l' dim dim'
  have zero : K.b (Fin.cast dim'.symm (Fin.last l')) = 0 := by
    rw [← lastK,p.base,base]
    rfl
  have signedK : ∀ᶠ a in atTop, K.anchors.point a (Fin.castAdd K.k (Fin.cast dim'.symm (Fin.last l'))) =
      w.current K (K.anchors.point a) * lateralSign sign := by
    filter_upwards [here.1.2.1,width] with a hit eq
    have readK := congrFun hit (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))
    rw [Retention.project,Fin.append_left,lastK] at readK
    change K.anchors.point a (Fin.castAdd K.k (Fin.cast dim'.symm (Fin.last l'))) = _ at readK
    rw [← clockRel a] at readK
    exact readK.trans ((signed (r a)).symm.trans (congrArg (· * lateralSign sign) eq.symm))
  have roomK : RoomIn K.anchors.point (w.current K ∘ K.anchors.point) pw
      (frozenSlice p.free K.anchors.point) K.field.core.realDomain := by
    obtain ⟨c,hc,ev⟩ := room
    refine ⟨c,hc,?_⟩
    filter_upwards [ev,width] with a hi he x hx
    apply hi
    refine ⟨?_,hx.2⟩
    change dist x (Dw.point a) < c * R.value (r a) ^ pw
    rw [← he]
    exact hx.1
  have added := R.addedRows_of_primitive_start G p node starts primitiveRows
  have lowerK := chain.closed_sensitivity one G p z here node free ordinary added regular
  -- the block replayed on the closed stage, and the cut
  obtain ⟨J,C,_,ins,structC,activeC,keepC,_,clock,map,replayFactors,cclosed,cquiet,noC⟩ :=
    InductionCases.closed_matched_physical_prefix_uncorrected B plain structural active same.symm p z here pairs
      pquiet
  -- the start room of the replay along its hits, moved from the room of the realization
  have hz : StrictMono z := fun a a' h => by
    rw [← clockRel a, ← clockRel a']
    exact R.extension.strictMono (hr h)
  have samplesSmall : Tendsto (fun t => X.samples i (B.index t)) atTop (𝓝 0) := by
    have coord : Tendsto (fun t => W.anchors.point t (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
        atTop (𝓝 0) := by
      have h := tendsto_pi_nhds.mp W.anchors.ordinary_converges (Fin.cast dim.symm (Fin.last l))
      have hb : W.b (Fin.cast dim.symm (Fin.last l)) = 0 := congrFun base _
      rw [hb] at h
      exact h
    have coordNorm : Tendsto (fun t => ‖W.anchors.point t (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))‖)
        atTop (𝓝 0) := by
      simpa only [norm_zero] using coord.norm
    apply squeeze_zero_norm' _ coordNorm
    filter_upwards [hits.strict.tendsto_atTop.eventually
      (monomial_eventually_le X.field X.anchors (X.first_nonnegative i nz))] with t ht
    have positive : 0 < X.leadingSize i nz (B.index t) := Real.exp_pos _
    have product : X.samples i (B.index t) = X.leadingSize i nz (B.index t) *
        X.history.value (X.division i nz) (X.anchors.point (B.index t)) := by
      rw [X.division_value i nz]
      change X.samples i (B.index t) = X.leadingSize i nz (B.index t) *
        (X.samples i (B.index t) / X.leadingSize i nz (B.index t))
      rw [mul_div_cancel₀ _ positive.ne']
    have value : X.history.value (X.division i nz) (X.anchors.point (B.index t)) =
        W.anchors.point t (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))) := by
      rw [← hits.exact_hit]
      exact read _ (W.anchors.admissible t)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, product, value, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ht
  have σBsmall : Tendsto (fun t => min 1 |X.samples i (B.index t)|) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).min samplesSmall.abs
    rwa [abs_zero, min_eq_right zero_le_one] at h
  obtain ⟨cR, pR, hcR, roomR⟩ := Retention.Admitted.startRoom_of_block (q := Retention.identity W)
    (clock := id) (v := z) adm hz (σ := fun t => min 1 |X.samples i (B.index t)|)
    (fun _ => le_min zero_le_one (abs_nonneg _)) σBsmall (Retention.identity_startRoomAlong W id _)
  have lower : p.StartRoomAlong id ((fun t => min 1 |X.samples i (B.index t)|) ∘ z) :=
    ⟨cR, pR, hcR, roomR⟩
  have hkC : J.k = K.k := C.sameFree
  have noK : ∀ q ∈ K.instructions.drop J.instructions.length, q ≠ .adjust := by
    intro q hq eq
    rw [← C.expands, List.drop_left] at hq
    rw [eq] at hq
    exact noC noAdjust hq
  have freeAnchors : ∀ᶠ c in atTop, ∀ j : Fin J.k,
      J.field.freeInput (J.anchors.point (J.indexAt K C.earlier c)) j =
        K.field.freeInput (K.anchors.point c) (Fin.cast hkC j) :=
    Eventually.of_forall fun c j => C.earlier.free_anchors_of_uncorrected noK hkC c j
  have sameFree : ∀ j : Fin W.k, (C.retention.free (Fin.cast B.sameFree.symm j)).val = (p.free j).val :=
    fun j => free_val_of_heq B.sameFree.symm hkC.symm ins.2.1.symm j
  have startC : C.retention.StartRoomAlong (J.indexAt K C.earlier)
      (fun a => min 1 |X.samples i (C.index a)|) :=
    Retention.StartRoomAlong.of_later_block (q := C.retention) (B := p) C.earlier hkC freeAnchors
      B.sameFree (B.earlier.keepsFreeDomain uncut) sameFree starts.project_anchors hz strictMono_id
      (fun _ => le_min zero_le_one (abs_nonneg _))
      (clock.mono fun a h => by
        change min 1 |X.samples i (C.index a)| ≤ min 1 |X.samples i (B.index (z a))|
        rw [h])
      (Eventually.of_forall fun _ => min_le_left _ _) lower
  have count : X.d = J.d := cclosed.count cquiet
  obtain ⟨t,ht,U,V,cut,keep,H,hp,hs,hitsH,inputH,indexH,changesH,hitsC0,_,mapC0,room0,free0⟩ :=
    Segment.closed_replay_hits_with_cut_and_clock B plain hits C p z here starts countWK ins count clock map
  let K₀ := (K.selectedCut ht cut keep).endpoint
  let C₀ := C.extend H.suffix
  let p₀ := p.readingCut ht cut keep
  let w₀ : StageWidth K₀ := w
  have pass : p₀.Passive := here.2.1.readingCut
  have dim₀ : K₀.n = l'+1 := dim'
  have zero₀ : K₀.b (Fin.cast dim₀.symm (Fin.last l')) = 0 := zero
  have one₀ : K₀.n+K₀.k = W.n+W.k+1 := oneK
  obtain ⟨reg₀,log₀,values₀⟩ := w.current_readingCut (ht := ht) (cut := cut) (keep := keep) log
  have anchor₀ (a : ℕ) : K₀.anchors.point a = K.anchors.point (t a) := rfl
  have hit₀ : ∀ᶠ a in atTop, K₀.anchors.point a (Fin.castAdd K₀.k (Fin.cast dim₀.symm (Fin.last l'))) =
      w₀.current K₀ (K₀.anchors.point a) * lateralSign sign := by
    filter_upwards [ht.tendsto_atTop.eventually signedK] with a ha
    have eq := values₀ _ (K₀.anchors.admissible a)
    change w₀.current K₀ (K₀.anchors.point a) = w.current K (K₀.anchors.point a) at eq
    rw [eq,anchor₀]
    exact ha
  let ν := w.current K ∘ K.anchors.point
  let ν₀ := w₀.current K₀ ∘ K₀.anchors.point
  have unitK : ∀ᶠ a in atTop, 0 ≤ ν a ∧ ν a ≤ 1 := by
    obtain ⟨pos,lim⟩ := regular.vanishes
    filter_upwards [pos,lim.eventually (gt_mem_nhds zero_lt_one)] with a ha hb
    exact ⟨ha.le,hb.le⟩
  have eqν : ν₀ = ν ∘ t := by
    funext a
    change w₀.current K₀ (K₀.anchors.point a) = w.current K (K.anchors.point (t a))
    exact (values₀ _ (K₀.anchors.admissible a)).trans (congrArg (w.current K) (anchor₀ a))
  have room₀ : RoomIn K₀.anchors.point ν₀ pw (frozenSlice p₀.free K₀.anchors.point) K₀.field.core.realDomain := by
    rw [eqν]
    have take := room0 unitK roomK
    rw [hp] at take
    exact take
  have posW : 0 < W.n := by omega
  obtain ⟨pos₀,lim₀⟩ := reg₀.vanishes
  have hν₀ : ∀ᶠ a in atTop, 0 ≤ ν₀ a ∧ ν₀ a ≤ 1 := by
    filter_upwards [pos₀,lim₀.eventually (gt_mem_nhds zero_lt_one)] with a ha hb
    exact ⟨ha.le,hb.le⟩
  -- the record store of the first ordinary input, before the promotion
  have posK₀ : 0 < K₀.n := by rw [dim₀]; exact Nat.succ_pos l'
  obtain ⟨okT,posT,storedT,_⟩ := K₀.store_ordinary (calculus.1 K₀).1 ⟨0,posK₀⟩
  let f₀ : PacketFormula (K₀.d+1) K₀.n K₀.m K₀.k := .ordinary ⟨0,posK₀⟩
  let T := K₀.history.storeSegment f₀ trivial okT posT storedT
  let K₁ := (K₀.history.absorb f₀ trivial okT posT storedT).endpoint
  let N := (Stage.store_tail K₀.slots K₀.anchors f₀ okT K₀.history.ready storedT).choose
  have hitsT : T.Hits := K₀.history.storeSegment_hits f₀ trivial okT posT storedT
  have plainT : T.Plain := K₀.history.storeSegment_plain f₀ trivial okT posT storedT
  have Tinput : T.input = id := K₀.history.storeSegment_input f₀ trivial okT posT storedT
  have insideT : ∀ x ∈ K₁.field.core.realDomain, x ∈ K₀.field.core.realDomain := by
    intro x hx
    have h := hitsT.inside hx
    rw [Tinput] at h
    exact h
  let p₁ : Retention W K₁ := p₀.storeRight f₀ trivial okT posT storedT
  have pass₁ : p₁.Passive := pass
  have dim₁ : K₁.n = l'+1 := dim₀
  have zero₁ : K₁.b (Fin.cast dim₁.symm (Fin.last l')) = 0 := zero₀
  have one₁ : K₁.n+K₁.k = W.n+W.k+1 := one₀
  let w₁ : StageWidth K₁ := R.widthAt K₁.d
  have log₁ : w₁.logRemainder K₁ := by
    rcases h : R.remainder with _ | ⟨c₀,v₀⟩
    · exact Or.inl (by simp only [w₁,FloorPlan.widthAt,h] <;> rfl)
    · exact Or.inr ⟨c₀,v₀,by simp only [w₁,FloorPlan.widthAt,h] <;> rfl⟩
  have reg₁ : w₁.Regular K₁ := Width.regular_of_log K₁ w₁ log₁
  have values₁₀ : ∀ x ∈ K₁.field.core.realDomain, w₁.current K₁ x = w₀.current K₀ x := by
    intro x hx
    have scale : K₁.field.scale x = K₀.field.scale x := by
      funext j
      have read := hitsT.current x hx j
      rw [Tinput] at read
      exact read
    have unitEq : K₁.history.value w₁.unit x = K₀.history.value w₀.unit x := by
      change K₁.history.value (R.widthAt K₁.d).unit x = K₀.history.value R.width.unit x
      rcases h : R.remainder with _ | ⟨c₀,v₀⟩
      · simp only [FloorPlan.widthAt,FloorPlan.width,h]
        rfl
      · simp only [FloorPlan.widthAt,FloorPlan.width,h]
        change (PacketFormula.logUnit c₀ v₀).eval (fun i => (K₁.slots i).value) (K₁.slots 0).scale x =
          (PacketFormula.logUnit c₀ v₀).eval (fun i => (K₀.slots i).value) (K₀.slots 0).scale x
        rw [FloorPlan.logUnit_value,FloorPlan.logUnit_value]
        rfl
    calc
      w₁.current K₁ x = K₁.history.value w₁.unit x *
          K₁.field.monomial (exponentOfCoordinates K₁.m w₁.exponent) x := Width.current_product K₁ w₁ x
      _ = K₀.history.value w₀.unit x * K₀.field.monomial (exponentOfCoordinates K₀.m w₀.exponent) x := by
        rw [unitEq]
        apply congrArg (K₀.history.value w₀.unit x * ·)
        unfold RealPacketField.monomial
        simp only [exponentCoordinates_ofCoordinates]
        change Real.exp (-(∑ j, R.exponent j * K₁.field.scale x j)) =
          Real.exp (-(∑ j, R.exponent j * K₀.field.scale x j))
        rw [scale]
      _ = w₀.current K₀ x := (Width.current_product K₀ w₀ x).symm
  have values₁ : ∀ x ∈ K₁.field.core.realDomain, w₁.current K₁ x = w.current K x :=
    fun x hx => (values₁₀ x hx).trans (values₀ x (insideT x hx))
  have hit₁ : ∀ᶠ a in atTop, K₁.anchors.point a (Fin.castAdd K₁.k (Fin.cast dim₁.symm (Fin.last l'))) =
      w₁.current K₁ (K₁.anchors.point a) * lateralSign sign := by
    filter_upwards [(tendsto_add_atTop_nat N).eventually hit₀] with a ha
    rw [values₁₀ _ (K₁.anchors.admissible a)]
    exact ha
  let ν₁ := w₁.current K₁ ∘ K₁.anchors.point
  have eqν₁₀ : ν₁ = ν₀ ∘ fun a => a + N := by
    funext a
    exact values₁₀ _ (K₁.anchors.admissible a)
  have eqν₁ : ν₁ = ν ∘ fun a => t (a + N) := by
    rw [eqν₁₀,eqν]
    rfl
  have room₁ : RoomIn K₁.anchors.point ν₁ pw (frozenSlice p₁.free K₁.anchors.point) K₁.field.core.realDomain := by
    have moved := K₀.history.roomIn_absorb f₀ trivial okT posT storedT room₀ hν₀
    rw [eqν₁₀]
    exact moved
  -- the promotion of the last coordinate on the stored chart
  obtain ⟨E,S,c,q,plainS,hitsS,nE,signQ,expQ,steps,residual,equation,roomS⟩ :=
    Endpoint.promote_last_with_log (W := W) (K := K₁) calculus l' dim₁ p₁ pass₁ posW one₁ zero₁ w₁ log₁ sign hit₁
  let C₁ := C₀.extend T
  have hitsC1 : C₁.Hits := hitsC0.extend hitsT plainT
  let Q := C₁.extend S
  have hQ : Q.Hits := hitsC1.extend hitsS plainS
  have projectH : H.input = p₀.project := by
    change H.retention.project ∘ H.atStart = p₀.project
    rw [inputH,hp,Function.comp_id]
    rfl
  have project₁ : p₁.project = H.input := projectH.symm
  have mapC1 : ∀ x ∈ K₁.field.core.realDomain, C₁.input x = B.input (p₁.project x) := by
    intro x hx
    rw [Segment.extend_input,Function.comp_apply,← plainT.input,Tinput,project₁]
    exact mapC0 x (insideT x hx)
  have last₁ : p₁.ordinary (Fin.cast dim.symm (Fin.last l)) = Fin.cast dim₁.symm (Fin.last l') :=
    pass₁.last_coordinate l l' dim dim₁
  have normalized (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
      X.history.value (X.division i nz) (Q.input x) = w₁.current K₁ (S.input x) * lateralSign sign := by
    have inside := hitsS.inside hx
    have hh : p₁.project (S.input x) ∈ W.field.core.realDomain := by
      rw [project₁]
      exact hitsH.inside (insideT _ inside)
    rw [Segment.extend_input,Function.comp_apply,← plainS.input,mapC1 _ inside,read _ hh,
      Retention.project,Fin.append_left,last₁]
    exact equation x hx
  have outUnit := Q.unit_of_direct_promotion hQ S plainS hitsS calculus i nz w₁ reg₁ sign normalized
  have dimE : E.n+E.k = X.n+X.k := by
    have freeE := S.sameFree
    have freeW := B.sameFree
    omega
  have freePos (j : Fin X.k) : Q.oldFree j = Fin.cast S.sameFree (p₁.free (B.oldFree j)) := by
    have relation : H.retention.sameInsertion C.retention := by rw [hp]; exact ins
    have r := (B.replay_positions C H plain relation).2 j
    apply Fin.ext
    have e : (C₀.oldFree j).val = (H.oldFree (B.oldFree j)).val := congrArg Fin.val r
    have f : (H.oldFree (B.oldFree j)).val = (p₀.free (B.oldFree j)).val := by
      simp only [Segment.oldFree,Fin.val_cast,hp]
      try rfl
    exact e.trans f
  have slices : frozenSlice Q.oldFree E.anchors.point =
      frozenSlice (fun j => Fin.cast S.sameFree (p₁.free j)) E.anchors.point := by
    funext a
    ext x
    constructor
    · intro hx j
      obtain ⟨v,hv⟩ : ∃ v, B.oldFree v = j := by
        rw [show B.oldFree = Fin.cast B.sameFree from funext plain.oldFree]
        exact (finCongr B.sameFree).surjective j
      change x (Fin.natAdd E.n (Fin.cast S.sameFree (p₁.free j))) =
        E.anchors.point a (Fin.natAdd E.n (Fin.cast S.sameFree (p₁.free j)))
      rw [← hv,← freePos]
      exact hx v
    · intro hx j
      rw [freePos]
      exact hx (B.oldFree j)
  obtain ⟨pos₁,lim₁⟩ := reg₁.vanishes
  have hν₁ : ∀ᶠ a in atTop, 0 ≤ ν₁ a ∧ ν₁ a ≤ 1 := by
    filter_upwards [pos₁,lim₁.eventually (gt_mem_nhds zero_lt_one)] with a ha hb
    exact ⟨ha.le,hb.le⟩
  have roomE := roomS p₁.free ν₁ pw hν₁ room₁
  rw [← slices] at roomE
  let ρ := fun a => min 1 |X.samples i (Q.clock a)|
  have fact (a : ℕ) : X.samples i (Q.index a) =
      X.leadingSize i nz (Q.index a) * ((ν₁ ∘ S.index) a * lateralSign sign) := by
    have eq := normalized (E.anchors.point a) (E.anchors.admissible a)
    rw [hQ.exact_hit,hitsS.exact_hit,X.division_value] at eq
    have no : X.leadingSize i nz (Q.index a) ≠ 0 := Real.exp_ne_zero _
    exact ((div_eq_iff no).mp eq).trans (mul_comm _ _)
  have absSign : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  have unit : ∀ᶠ a in atTop, 0 < Q.hitScale ρ a ∧ Q.hitScale ρ a ≤ (ν₁ ∘ S.index) a := by
    filter_upwards [hQ.strict.tendsto_atTop.eventually (monomial_eventually_le X.field X.anchors (X.first_nonnegative i nz)),
      hitsS.strict.tendsto_atTop.eventually pos₁] with a small positive
    change min 1 |X.samples i (Q.index a)| > 0 ∧ min 1 |X.samples i (Q.index a)| ≤ _
    change 0 < (ν₁ ∘ S.index) a at positive
    rw [fact,abs_mul,abs_mul,absSign,mul_one,abs_of_pos positive]
    have leading : 0 < X.leadingSize i nz (Q.index a) := Real.exp_pos _
    exact ⟨lt_min one_pos (mul_pos (abs_pos.mpr leading.ne') positive),
      (min_le_right _ _).trans (mul_le_of_le_one_left positive.le small)⟩
  have lim : Tendsto (Q.hitScale ρ) atTop (𝓝 0) := by
    apply squeeze_zero' (unit.mono fun _ h => h.1.le) (unit.mono fun _ h => h.2)
    exact lim₁.comp hitsS.strict.tendsto_atTop
  have roomQ := roomE.smaller_base (unit.mono fun _ h => ⟨h.1.le,h.2⟩)
  have struct₀ : ∀ v ∈ C₀.changes, v.Structural := by
    rw [Segment.extend_changes]
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact structC v h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      change u ∈ H.changes at hu
      rw [changesH] at hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Change.Structural.cast _ _ trivial
      · obtain rfl := List.mem_singleton.mp hu
        exact Change.Structural.cast _ _ trivial
  have struct₁ : ∀ v ∈ C₁.changes, v.Structural := by
    rw [Segment.extend_changes]
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact struct₀ v h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      have hu' : u ∈ ([.store f₀] : List (Change K₀.m K₀.k)) := hu
      obtain rfl := List.mem_singleton.mp hu'
      exact Change.Structural.cast _ _ trivial
  have shapes₀ : C₀.shape = C.shape := by
    rw [Segment.shape,Segment.extend_changes,List.filterMap_append]
    change C.shape ++ (H.changes.map (Change.cast C.sameFlag.symm C.sameFree.symm)).filterMap Change.shape = C.shape
    rw [changesH]
    have noShapes {a b a' b' d : ℕ} (hm : a = a') (hk : b = b') (O : Set (Space d)) (V : Set (Space b)) :
        (([.select,.narrow O V] : List (Change a b)).map (Change.cast hm hk)).filterMap Change.shape = [] := by
      subst a'
      subst b'
      rfl
    have empty := noShapes C.sameFlag.symm C.sameFree.symm U V
    rw [empty,List.append_nil]
  have shapes₁ : C₁.shape = C.shape := by
    rw [← shapes₀]
    exact C₀.extend_shape_empty (S := T) rfl
  -- the store of the added ordinary input
  have storesQ : Q.StoresRecords := by
    have e : Q.changes = C₀.changes ++ (Change.cast C₀.sameFlag.symm C₀.sameFree.symm
        (Change.store (PacketFormula.ordinary (⟨0,posK₀⟩ : Fin K₀.n) : PacketFormula (K₀.d+1) K₀.n K₀.m K₀.k)) ::
        S.changes.map (Change.cast C₁.sameFlag.symm C₁.sameFree.symm)) := by
      rw [Segment.extend_changes,Segment.extend_changes,List.append_assoc]
      rfl
    intro j fresh
    have early : j.val < J.n-X.n := (ins.2.2.1.ordinary_not_range j).mp
      ((Retention.position_ordinary_not_range j).mp fresh)
    have kk : W.k ≤ K.k := by
      have bound := Fintype.card_le_of_injective p.free p.free.injective
      rw [Fintype.card_fin,Fintype.card_fin] at bound
      exact bound
    have diff : J.n-X.n = K.n-W.n := ins.2.2.2
    have zeroJ : j.val = 0 := by omega
    refine ⟨C₀.changes.length,K₀.d+1,K₀.n,⟨0,posK₀⟩,?_,?_⟩
    · rw [e,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,Change.cast_store_ordinary]
    · rw [e,List.take_append_of_le_length le_rfl,List.take_length,zeroJ]
      have keep₀ : ∀ sh ∈ C₀.changes.filterMap Change.shape, sh.keeps (.ordinary j.val) (.ordinary j.val) := by
        change ∀ sh ∈ C₀.shape, _
        rw [shapes₀]
        exact keepC _ early
      have pres := Change.preserves_of_each C₀.changes (.ordinary j.val) keep₀
      rw [zeroJ] at pres
      exact pres
  -- the star room: the start room of the realization, the room of the uncut block,
  -- the free room of the cut, the store and the uncut promotion
  have keepsQ : Q.KeepsRoom ρ := by
    have admR : p.Admitted (R.extension.subsequence ∘ r) := by
      have e : R.extension.subsequence ∘ r = z := funext clockRel
      rw [e]
      exact adm
    obtain ⟨c₁,P₁,hc₁,start₁⟩ := admR.startRoom_of_block (q := Retention.identity W) hr
      (fun a => (R.positive a).le) vanish (Retention.identity_startRoomAlong W _ _)
    have keepB := (B.earlier.keepsFreeDomain uncut) B.sameFree 1
    have uncutT : ∀ q ∈ K₁.instructions.drop K₀.instructions.length, q.noCut :=
      T.uncut_of_single rfl (by simp [Change.IsNarrow])
    have keepT := (T.earlier.keepsFreeDomain uncutT) T.sameFree 1
    have uncutS : ∀ q ∈ E.instructions.drop K₁.instructions.length, q.noCut :=
      S.uncut_of_single steps (by simp [Change.IsNarrow])
    have keepS := (S.earlier.keepsFreeDomain uncutS) S.sameFree 1
    obtain ⟨hkH,oldH⟩ := H.earlier.oldFree
    obtain ⟨hkT,oldT⟩ := T.earlier.oldFree
    obtain ⟨hkS,oldS⟩ := S.earlier.oldFree
    have shift : StrictMono fun b : ℕ => b + N := fun _ _ h => Nat.add_lt_add_right h N
    have sel : StrictMono fun a => t (S.index a + N) := ht.comp (shift.comp hitsS.strict)
    have smallR : ∀ᶠ a in atTop, R.value (r a) ≤ 1 :=
      (vanish.comp hr.tendsto_atTop).eventually (ge_mem_nhds one_pos)
    refine ⟨min c₁ 1, P₁, lt_min hc₁ one_pos, ?_⟩
    filter_upwards [keepS, unit, sel.tendsto_atTop.eventually start₁, sel.tendsto_atTop.eventually here.1.2.1,
      sel.tendsto_atTop.eventually width, sel.tendsto_atTop.eventually smallR,
      (here.1.1.comp sel).tendsto_atTop.eventually keepB, hitsS.strict.tendsto_atTop.eventually keepT]
      with a hS hu hroom hproj hwidth hsmall hB hT1 x dx frozen seg
    -- the free inputs of the anchors
    have anchorFree₁ (j : Fin K₁.k) :
        E.field.freeInput (E.anchors.point a) (Fin.cast S.sameFree j) =
          K₁.field.freeInput (K₁.anchors.point (S.index a)) j := by
      have h := hitsS.explicit _ (E.anchors.admissible a) j
      rw [hitsS.exact_hit, plainS.oldFree] at h
      exact h.symm
    have anchorFree (j : Fin K.k) :
        E.field.freeInput (E.anchors.point a) (Fin.cast S.sameFree j) =
          K.field.freeInput (K.anchors.point (t (S.index a + N))) j := anchorFree₁ j
    have scLe : Q.hitScale ρ a ≤ R.value (r (t (S.index a + N))) := by
      have e₁ : (ν₁ ∘ S.index) a = ν (t (S.index a + N)) := congrFun eqν₁ (S.index a)
      have e₂ : ν (t (S.index a + N)) = R.value (r (t (S.index a + N))) := hwidth
      exact hu.2.trans (e₁.trans e₂).le
    have scPos : 0 < Q.hitScale ρ a := hu.1
    have powLe : Q.hitScale ρ a ^ P₁ ≤ R.value (r (t (S.index a + N))) ^ P₁ :=
      pow_le_pow_left₀ scPos.le scLe P₁
    have powOne : Q.hitScale ρ a ^ P₁ ≤ 1 := pow_le_one₀ scPos.le (scLe.trans hsmall)
    have dx₁ : dist x (E.field.freeInput (E.anchors.point a)) < c₁ * R.value (r (t (S.index a + N))) ^ P₁ :=
      dx.trans_le (mul_le_mul (min_le_left _ _) powLe (pow_nonneg scPos.le _) hc₁.le)
    have dx₂ : dist x (E.field.freeInput (E.anchors.point a)) < 1 :=
      dx.trans_le ((mul_le_mul (min_le_right _ _) powOne (pow_nonneg scPos.le _) zero_le_one).trans_eq
        (one_mul 1))
    let u : Space K.k := fun j => x (Fin.cast S.sameFree j)
    have du : dist u (K.field.freeInput (K.anchors.point (t (S.index a + N)))) =
        dist x (E.field.freeInput (E.anchors.point a)) := by
      have e : K.field.freeInput (K.anchors.point (t (S.index a + N))) =
          fun j => E.field.freeInput (E.anchors.point a) (Fin.cast S.sameFree j) :=
        funext fun j => (anchorFree j).symm
      rw [e]
      exact dist_comp_cast S.sameFree _ _
    have frozenK : ∀ j,
        u (K.oldFree j) = K.field.freeInput (K.anchors.point (t (S.index a + N))) (K.oldFree j) := by
      intro j
      have idx : Fin.cast S.sameFree (K.oldFree j) = E.oldFree j :=
        Fin.ext ((congrArg Fin.val (oldH j)).trans ((congrArg Fin.val (oldT j)).trans (congrArg Fin.val (oldS j))))
      change x (Fin.cast S.sameFree (K.oldFree j)) = _
      rw [idx, frozen, ← idx]
      exact anchorFree _
    -- the segment of the retained free inputs lies in the free room of the block end
    have segK : segment ℝ
        (fun j => K.field.freeInput (K.anchors.point (t (S.index a + N))) (p.free ((Retention.identity W).free j)))
        (fun j => u (p.free ((Retention.identity W).free j))) ⊆ W.field.core.freeDomain := by
      rintro y ⟨α,β,hα,hβ,hαβ,rfl⟩
      apply hB
      · apply seg
        refine ⟨α,β,hα,hβ,hαβ,?_⟩
        funext j
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        rw [freePos, plain.oldFree, anchorFree]
        rfl
      · intro j
        have readW : W.anchors.point (z (t (S.index a + N))) (Fin.natAdd W.n j) =
            K.field.freeInput (K.anchors.point (t (S.index a + N))) (p.free j) := by
          have hp' : p.project (K.anchors.point (t (S.index a + N))) = W.anchors.point (z (t (S.index a + N))) :=
            hproj
          rw [← hp']
          change p.project (K.anchors.point (t (S.index a + N))) (Fin.natAdd W.n j) =
            K.anchors.point (t (S.index a + N)) (Fin.natAdd K.n (p.free j))
          rw [Retention.project,Fin.append_right]
        change |α * K.field.freeInput (K.anchors.point (t (S.index a + N))) (p.free j) + β * u (p.free j) -
          W.anchors.point (z (t (S.index a + N))) (Fin.natAdd W.n j)| ≤ 1
        rw [readW]
        have d := dist_le_pi_dist u (K.field.freeInput (K.anchors.point (t (S.index a + N)))) (p.free j)
        rw [Real.dist_eq, du] at d
        have key : α * K.field.freeInput (K.anchors.point (t (S.index a + N))) (p.free j) + β * u (p.free j) -
            K.field.freeInput (K.anchors.point (t (S.index a + N))) (p.free j) =
            β * (u (p.free j) - K.field.freeInput (K.anchors.point (t (S.index a + N))) (p.free j)) := by
          have hα' : α = 1 - β := by linarith
          rw [hα']
          ring
        rw [key, abs_mul, abs_of_nonneg hβ]
        calc β * |u (p.free j) - K.field.freeInput (K.anchors.point (t (S.index a + N))) (p.free j)|
            ≤ 1 * 1 := mul_le_mul (by linarith) (d.trans dx₂.le) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have inK : u ∈ K.field.core.freeDomain := hroom u (du.trans_lt dx₁) frozenK segK
    have retained : u ∘ p.free ∈ W.field.core.freeDomain := segK (right_mem_segment ℝ _ _)
    have inK₀ : u ∈ K₀.field.core.freeDomain := free0 (S.index a + N) u inK retained (du.trans_lt dx₂)
    have inK₁ : u ∈ K₁.field.core.freeDomain := by
      apply hT1 u inK₀
      intro j
      have d := dist_le_pi_dist x (E.field.freeInput (E.anchors.point a)) (Fin.cast S.sameFree j)
      rw [Real.dist_eq, anchorFree₁] at d
      exact d.trans dx₂.le
    apply hS x inK₁
    intro j
    have d := dist_le_pi_dist x (E.field.freeInput (E.anchors.point a)) j
    rw [Real.dist_eq] at d
    exact d.trans dx₂.le
  refine ⟨J,K₁,E,C₁,S,p₁,w₁,l',dim₁,c,q,pw,hQ,hitsC1,plainS,hitsS,struct₁,shapes₁ ▸ activeC,?_,pass₁,
    one₁,?_,?_,steps,residual,nE,dimE,reg₁,log₁,signQ,expQ,?_,?_,equation,normalized,?_,?_,?_,outUnit,hpw,lim,?_,
    roomQ,cclosed,cquiet,keepsQ,storesQ,?_⟩
  · exact ins
  · have factorsT : C₁.literalFactors = C₀.literalFactors := by
      rw [Segment.literalFactors,Segment.extend_changes,List.flatMap_append,Change.flatMap_cast,List.flatMap_append]
      change C₀.literalFactors ++ ([Change.store f₀].flatMap Change.instructions).flatMap
        (Instruction.literalExponents J.m) = C₀.literalFactors
      simp [f₀,Change.instructions,Instruction.literalExponents,PacketFormula.literalExponents]
    have factors₀ : C₀.literalFactors = C.literalFactors := by
      rw [Segment.literalFactors,Segment.extend_changes,List.flatMap_append,Change.flatMap_cast,List.flatMap_append]
      change C.literalFactors ++ (H.changes.flatMap Change.instructions).flatMap (Instruction.literalExponents J.m) = C.literalFactors
      rw [changesH]
      simp [Change.instructions,Instruction.literalExponents]
    exact factorsT.trans (factors₀.trans replayFactors)
  · rw [shapes₁]
    exact keepC
  · refine ⟨fun a => H.index (a + N),hitsH.strict.comp (fun _ _ h => Nat.add_lt_add_right h N),fun a => ?_⟩
    rw [project₁]
    exact hitsH.exact_hit (a + N)
  · exact mapC1
  · intro x hx
    rw [project₁]
    exact hitsH.inside (insideT x hx)
  · let ξ : Fin (K.n+K.k) := Fin.cast (by rw [dim']; rfl) q.directSlot
    have outside : ξ ∉ range p.position := residual
    have shift : StrictMono fun b : ℕ => b + N := fun _ _ h => Nat.add_lt_add_right h N
    have sel : StrictMono fun a => t (S.index a + N) := ht.comp (shift.comp hitsS.strict)
    filter_upwards [sel.tendsto_atTop.eventually (lowerK ξ outside)] with a ha
    have inRoom := K₁.anchors.admissible (S.index a)
    have eqFun : w₁.current K₁ =ᶠ[𝓝 (K₁.anchors.point (S.index a))] w.current K := by
      filter_upwards [K₁.field.core.realDomain_open.mem_nhds inRoom] with x hx
      exact values₁ x hx
    have read := values₁ _ inRoom
    rw [hitsS.exact_hit]
    change w₁.current K₁ (K₁.anchors.point (S.index a)) / 2 ≤
      |fderiv ℝ (w₁.current K₁) (K₁.anchors.point (S.index a)) (Pi.single ξ 1)|
    rw [read,eqFun.fderiv_eq]
    exact ha
  · filter_upwards [unit] with a ha
    rw [hitsS.exact_hit]
    exact ha.2
  · filter_upwards [unit] with a ha
    exact ⟨ha.1,min_le_left _ _⟩
  · exact Segment.startRoomAlong_extend C₁ S (fun t => min 1 |X.samples i t|)
      (Segment.startRoomAlong_extend C₀ T (fun t => min 1 |X.samples i t|)
        (Segment.startRoomAlong_extend C H.suffix (fun t => min 1 |X.samples i t|) startC))

#print axioms closed_promotion_block

end Segment

end Hilbert16.CleanRoom
