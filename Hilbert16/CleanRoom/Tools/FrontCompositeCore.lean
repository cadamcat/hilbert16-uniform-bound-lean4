import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.ClosedAddedInputs
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFreeResiduals
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.CompositeLateAdded
import Hilbert16.CleanRoom.Tools.FrontCompositeAlignment
import Hilbert16.CleanRoom.Tools.FrontNormalization
import Hilbert16.CleanRoom.Tools.LateAddedAlong
import Hilbert16.CleanRoom.Tools.LateAddedInputs
import Hilbert16.CleanRoom.Tools.LateBefore
import Hilbert16.CleanRoom.Tools.PaddedChain
import Hilbert16.CleanRoom.Tools.ReplayedOnBlock
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.ShiftedClosedStart
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.StageBlockCut
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.ZeroAfterAnchors
/-! # The bounded prefix replayed on a lift whose records are corrected in front

The plain prefix is replayed on the closed start of the lift, and followed by
the lift it is replayed on the closed start of the smaller block, as in the
uncorrected composition. When the lift reads its start exactly, its start holds
one correction in front and its later corrections leave the records, and the
prefix holds one correction, both replays read their starts exactly, the second
along the clock of the smaller block: the partner of the start of the prefix
lies after the correction in front, so the records pass from it to the start of
the lift, and the smaller block holds the inputs which it adds along its clock.
When the start of the lift opens with a selection and a correction and the
prefix opens with an operation which does not open, the composite block holds
the inputs which it adds along its clock, and its start ends with a restriction
whenever the start of the prefix does.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,383–401,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The added inputs pass from a stage of a retest which holds them to its end,
when every operation keeps the first block of ordinary inputs and the
corrections from some earlier index on leave the added inputs. -/
theorem Retention.passesAdded_after {U W' : Endpoint source} (r : Retention U W')
    (keep : ∀ q ∈ W'.path, KeepsFirst (W'.n - U.n) q.instruction) {L : ℕ} {S : InputPlace → Prop}
    (still : W'.StillAfter L S) (ord : ∀ l < W'.n - U.n, S (.ordinary l))
    (fr : ∀ j ∈ r.freshFree, S (.free j)) {p : ℕ} (hL : L ≤ p) (hp : W'.n - U.n ≤ (W'.atStep p).n)
    (hpW : p ≤ W'.path.length) :
    (W'.atStep p).PassesAdded W' (W'.atStep_earlier p) (W'.n - U.n) r.freshFree := by
  have full := W'.passesAdded_steps (p := p) (e := W'.n - U.n) (fresh := r.freshFree)
    (W'.path.length - p) (by omega)
    (fun c h₁ h₂ => by
      have h := Endpoint.size_from keep hp (c - p) (by omega)
      rwa [Nat.add_sub_cancel' h₁] at h)
    (fun c i _ _ read => by
      intro N b' c' L' hi j' small
      have mem : i ∈ W'.instructions := by
        obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp read
        exact heq ▸ List.getElem_mem hlt
      simp only [Endpoint.instructions, List.mem_map] at mem
      obtain ⟨q, hq, eq⟩ := mem
      have kept := keep q hq
      rw [eq, hi] at kept
      exact keepsFirst_affine kept j' small)
    (fun c h₁ _ read a => still.keepsInputsAt ord fr (hL.trans h₁) read a)
  exact full.congr rfl (by rw [Nat.add_sub_cancel' hpW, W'.atStep_length]) _

set_option maxHeartbeats 4000000 in
/-- `Segment.replayed_on_block`, together with the closed pairing of the two
paths after the partner charts. -/
theorem Segment.replayed_on_block_suffix (solved : SolvedRoomCofinal source)
    {X I E : Endpoint source} (W : Segment X I E) (closedW : W.retention.Closed W.clock)
    (quietW : W.retention.NoQuietStores)
    {K V : Endpoint source} (B : Segment E K V) (closedB : B.retention.Closed B.clock)
    (quietB : B.retention.NoQuietStores) :
    ∃ (J : Endpoint source) (later : J.Earlier K) (q : Retention I J) (t : ℕ → ℕ) (R : Segment X J K),
      q.Closed t ∧ q.FrontRoom ∧ B.retention.sameInsertion q ∧ B.retention.SlotsAlong q ∧
      (∀ᶠ a in atTop, t (J.indexAt K later a) = I.indexAt E W.earlier (B.clock a)) ∧
      (B.retention.AlongFree fun z => q.project (J.inputAt K later z) = I.inputAt E W.earlier (B.retention.project z)) ∧
      q.NoQuietStores ∧ (∀ x ∈ E.path, x.before = I → ¬ x.instruction.Opens → q.LastKind) ∧
      Retention.ClosedPairs B.retention B.clock false true (E.path.drop I.path.length) (K.path.drop J.path.length) ∧
      R.retention = W.retention.compose q ∧ R.clock = W.clock ∘ t ∧ R.earlier = later ∧
      B.retention.ReplayedBy B.clock q W R ∧
      (R.extend B.suffix).retention.Closed (R.extend B.suffix).clock ∧
      (R.extend B.suffix).retention.NoQuietStores ∧ (R.extend B.suffix).retention.Passive ∧
      ∀ᶠ a in atTop, (R.extend B.suffix).index a = W.index (B.index a) := by
  obtain ⟨here, pairs⟩ := closedB.frontStage_pairs
  obtain ⟨J, later, q, t, qclosed, room, ins, slots, clock, maps, qquiet, last, suffix, replay⟩ :=
    Retention.Closed.replayed_blocks_suffix here pairs W
  have compClosed : (W.retention.compose q).Closed (W.clock ∘ t) :=
    Retention.Closed.compose_closed solved closedW qclosed
  obtain ⟨R, ret, rclock, rearlier, rep⟩ := replay compClosed.starts
  have quietQ : q.NoQuietStores := qquiet quietB
  have closedR : (R.extend B.suffix).retention.Closed (R.extend B.suffix).clock := by
    change R.retention.Closed R.clock
    rw [ret, rclock]
    exact compClosed
  have quietR : (R.extend B.suffix).retention.NoQuietStores := by
    change R.retention.NoQuietStores
    rw [ret]
    exact Retention.NoQuietStores.compose quietW quietQ qclosed
  have index : ∀ᶠ a in atTop, (R.extend B.suffix).index a = W.index (B.index a) := by
    obtain ⟨N, late⟩ := eventually_atTop.mp clock
    filter_upwards [eventually_ge_atTop N] with a ha
    rw [Segment.extend_index]
    change R.clock (J.indexAt K later (K.indexAt V B.earlier a)) =
      W.clock (I.indexAt E W.earlier (B.clock (K.indexAt V B.earlier a)))
    rw [rclock, Function.comp_apply]
    congr 1
    exact late _ (le_trans ha ((Endpoint.indexAt_strictMono B.earlier).id_le a))
  exact ⟨J, later, q, t, R, qclosed, room, ins, slots, clock, maps, quietQ, last, suffix, ret, rclock, rearlier, rep,
    closedR, quietR, closedR.passive, index⟩

set_option maxHeartbeats 4000000 in
/-- The plain prefix `C`, a closed lift `VV` whose start holds one correction in
front and leaves the records after it, and the closed block `B` of the smaller
family, composed as in `bounded_composite_core`; both replays read their starts
exactly at the end of the start of the block they are replayed on, the second
along the clock `σB` of the block. The block holds its added inputs along that
clock, and every correction of the prefix follows one of its late operations.
When the start of the lift opens with a selection and the prefix with an
operation which does not open, the composite block holds the inputs which it
adds along the clock of the smaller block read through its start, and ends with
a restriction whenever the start of the prefix does. -/
theorem front_composite_aligned (solved : SolvedRoomCofinal source)
    {X W' U D : Endpoint source} (C : Segment X X W') (plain : C.Plain) (hits : C.Hits)
    (oneAdjust : (W'.path.drop X.path.length).countP (fun x => x.instruction.isAdjust) ≤ 1)
    (VV : Segment W' U D) (closedV : VV.retention.Closed VV.clock) (quietV : VV.retention.NoQuietStores)
    (alignedV : VV.ReferenceAligned)
    (sel : U.instructions[0]? = some .select) (front : U.instructions[1]? = some .adjust)
    (laterAdj : 1 ≤ (U.path.drop 2).countP (fun y => y.instruction.isAdjust))
    {S : InputPlace → Prop} (still : U.StillAfter 2 S)
    (ord : ∀ l < U.n - W'.n, S (.ordinary l)) (fr : ∀ j ∈ VV.retention.freshFree, S (.free j))
    {I' V' : Endpoint source} (B : Segment D I' V') (closedB : B.retention.Closed B.clock)
    (quietB : B.retention.NoQuietStores) {σB : ℕ → ℕ} (lateB : B.retention.LateAddedAlong σB)
    (hσB : Tendsto σB atTop atTop)
    (lateC : Instruction.LateBefore False (W'.instructions.drop X.path.length))
    (lateMem : ∃ i ∈ W'.instructions.drop X.path.length, i.Late)
    (headC : ∃ i, W'.instructions[X.path.length]? = some i ∧ ¬ i.Opens) :
    ∃ (X' : Endpoint source) (q₁ : Retention X X') (t₁ : ℕ → ℕ) (R₁ : Segment X X' U)
      (J : Endpoint source) (q₂ : Retention X' J) (t₂ : ℕ → ℕ) (R₂ : Segment X J I'),
      q₁.Closed t₁ ∧ VV.retention.sameInsertion q₁ ∧ VV.retention.SlotsAlong q₁ ∧
      R₁.retention = C.retention.compose q₁ ∧ R₁.clock = C.clock ∘ t₁ ∧
      VV.retention.ReplayedBy VV.clock q₁ C R₁ ∧
      q₂.Closed t₂ ∧ B.retention.sameInsertion q₂ ∧ B.retention.SlotsAlong q₂ ∧
      R₂.retention = (R₁.extend VV.suffix).retention.compose q₂ ∧
      R₂.clock = (R₁.extend VV.suffix).clock ∘ t₂ ∧
      B.retention.ReplayedBy B.clock q₂ (R₁.extend VV.suffix) R₂ ∧
      (R₂.extend B.suffix).retention.Closed (R₂.extend B.suffix).clock ∧
      (R₂.extend B.suffix).retention.NoQuietStores ∧ (R₂.extend B.suffix).retention.Passive ∧
      (∀ᶠ a in atTop, (R₂.extend B.suffix).index a = C.index (VV.index (B.index a))) ∧
      R₁.ReferenceAligned ∧ J.AnchorsKeptAlong I' R₂.earlier σB ∧
      (R₂.extend B.suffix).retention.LateAddedAlong (J.indexAt I' R₂.earlier ∘ σB) ∧
      VV.retention.AlongFree (fun z => q₁.project (X'.inputAt U R₁.earlier z) =
        X.inputAt W' C.earlier (VV.retention.project z)) ∧
      B.retention.AlongFree (fun z => q₂.project (J.inputAt I' R₂.earlier z) =
        X'.inputAt D (R₁.extend VV.suffix).earlier (B.retention.project z)) ∧
      (∀ᶠ a in atTop, t₁ (X'.indexAt U R₁.earlier a) = X.indexAt W' C.earlier (VV.clock a)) ∧
      (∀ᶠ a in atTop, t₂ (J.indexAt I' R₂.earlier a) = X'.indexAt D (R₁.extend VV.suffix).earlier (B.clock a)) ∧
      q₂.NoQuietStores ∧ J.KeepsFirstInputs I' R₂.earlier (J.n - X'.n) ∧ q₂.freshFree = B.retention.freshFree ∧
      (∃ i, I'.instructions[J.path.length]? = some i ∧ ¬ i.Opens) ∧
      (R₂.extend B.suffix).retention.LastKind := by
  have closedC : C.retention.Closed C.clock := by
    rw [plain.1, plain.2]
    exact .unchanged X
  have quietC : C.retention.NoQuietStores := by
    rw [plain.1]
    exact Retention.identity_noQuietStores X
  obtain ⟨X', later₁, q₁, t₁, R₁, closed₁, _, ins₁, slots₁, clock₁, maps₁, _, last₁, suffix₁, ret₁, rclock₁, _,
    rep₁, closedW, quietW, _, index₁⟩ := C.replayed_on_block_suffix solved closedC quietC VV closedV quietV
  obtain ⟨J, later₂, q₂, t₂, R₂, closed₂, _, ins₂, slots₂, clock₂, maps₂, quiet₂, last₂, suffix₂, ret₂, rclock₂, _,
    rep₂, closedX, quietX, passX, index₂⟩ :=
    (R₁.extend VV.suffix).replayed_on_block_suffix solved closedW quietW B closedB quietB
  -- the partner of the start of the prefix lies after the correction in front
  have deep : 2 ≤ X'.path.length :=
    Retention.ClosedPairs.partner_after_front suffix₁ oneAdjust front laterAdj
  -- the replayed prefix passes the records to the start of the lift
  have keepV : ∀ y ∈ U.path, KeepsFirst (U.n - W'.n) y.instruction := closedV.frontStage_pairs.2.keeps
  have cnt₁ : X'.n - X.n = U.n - W'.n := ins₁.2.2.2
  have atX' : U.atStep X'.path.length = X' := later₁.atStep_length
  have pass₀ := Retention.passesAdded_after VV.retention keepV still ord fr deep
    (by rw [atX']; omega) (Endpoint.Earlier.length_le later₁)
  have freshEq₁ : q₁.freshFree = VV.retention.freshFree :=
    fresh_eq_of_heq C.earlier.counts.2 later₁.counts.2 ins₁.2.1
  have pass₁ : X'.PassesAdded U later₁ (X'.n - X.n) q₁.freshFree := by
    rw [cnt₁, freshEq₁]
    exact pass₀.congr atX' rfl later₁
  have aligned₁ := Retention.aligned_on_block C (plain.referenceAligned hits) closedV.starts
    closedV.strictMono.tendsto_atTop closed₁.starts ins₁.2.2.1 later₁ clock₁ maps₁ pass₁ (by omega)
  -- the lift reads its start exactly
  have alignedW : (R₁.extend VV.suffix).ReferenceAligned :=
    Segment.referenceAligned_of_trans _ later₁ VV.earlier aligned₁ alignedV
  -- the smaller block passes the inputs which it adds
  obtain ⟨_, pairsB⟩ := closedB.frontStage_pairs
  have cnt₂ : J.n - X'.n = I'.n - D.n := ins₂.2.2.2
  have atJ : I'.atStep J.path.length = J := later₂.atStep_length
  -- every correction of the block's start after the composite stage follows a late operation
  have lateU : Instruction.LateBefore False ((U.path.drop X'.path.length).map Position.instruction) :=
    suffix₁.lateBefore id (by rw [List.map_drop]; exact lateC)
  obtain ⟨i₀, hi₀, late₀⟩ := lateMem
  have hi₀' : i₀ ∈ (W'.path.drop X.path.length).map Position.instruction := by
    rw [List.map_drop]
    exact hi₀
  obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hi₀'
  obtain ⟨y₀, hy₀, lateY⟩ := suffix₁.late_mem hx₀ late₀
  have lateD : Instruction.LateBefore False ((D.path.drop X'.path.length).map Position.instruction) := by
    have lenU : X'.path.length ≤ U.instructions.length := by
      rw [show U.instructions.length = U.path.length by simp [Endpoint.instructions]]
      exact Endpoint.Earlier.length_le later₁
    have split : (D.path.drop X'.path.length).map Position.instruction =
        (U.path.drop X'.path.length).map Position.instruction ++ VV.changes.flatMap Change.instructions := by
      rw [List.map_drop, List.map_drop]
      change D.instructions.drop X'.path.length = U.instructions.drop X'.path.length ++ _
      rw [← VV.expands, List.drop_append_of_le_length lenU]
    rw [split]
    exact lateU.append _ (Or.inr ⟨y₀.instruction, List.mem_map.mpr ⟨y₀, hy₀, rfl⟩, lateY⟩)
  have lateI : Instruction.LateBefore False ((I'.path.drop J.path.length).map Position.instruction) :=
    suffix₂.lateBefore id lateD
  have lateAt : ∀ c, J.path.length ≤ c → I'.instructions[c]? = some .adjust → I'.LateAt c := by
    intro c hc adj
    have e : ((I'.path.drop J.path.length).map Position.instruction)[c - J.path.length]? = some .adjust := by
      rw [List.map_drop, List.getElem?_drop, Nat.add_sub_cancel' hc]
      exact adj
    rcases lateI.get _ e with h | ⟨k', hk', i, hi, late⟩
    · exact h.elim
    · refine ⟨J.path.length + k', by omega, i, ?_, late⟩
      rw [List.map_drop, List.getElem?_drop] at hi
      exact hi
  have freshEq₂ : q₂.freshFree = B.retention.freshFree :=
    fresh_eq_of_heq (R₁.extend VV.suffix).earlier.counts.2 later₂.counts.2 ins₂.2.1
  have inputs₂ : J.KeepsFirstInputs I' later₂ (J.n - X'.n) := by
    rw [cnt₂]
    exact (Endpoint.keepsFirstInputs_of_keeps pairsB.keeps (p := J.path.length) (by rw [atJ]; omega)
      (Endpoint.Earlier.length_le later₂)).congr atJ rfl later₂
  have anchors₂ : J.AddedAlong I' later₂ (J.n - X'.n) q₂.freshFree σB := by
    rw [cnt₂, freshEq₂]
    exact lateB J later₂ lateAt
  have aligned₂ := Retention.aligned_on_block_along (R₁.extend VV.suffix) alignedW closedB.starts
    closedB.strictMono.tendsto_atTop closed₂.starts ins₂.2.2.1 later₂ clock₂ maps₂ inputs₂ hσB anchors₂ (by omega)
  -- the inputs which the composite adds, along the clock of the smaller block
  have pass : ∀ c, 2 ≤ c → c ≤ X'.path.length → ∀ e', e' ≤ X'.n - X.n → e' ≤ (X'.atStep c).n →
      (X'.atStep c).PassesAdded X' (X'.atStep_earlier c) e' q₁.freshFree := by
    intro c h2 hc e' he hn
    have stc : U.atStep c = X'.atStep c := later₁.atStep_le hc
    have hU := Retention.passesAdded_between VV.retention keepV still ord fr (p := c) (p' := X'.path.length)
      (e := e') h2 (by omega) (by rw [stc]; exact hn) hc (Endpoint.Earlier.length_le later₁)
    rw [freshEq₁]
    exact hU.congr stc atX' _
  have preX : U.instructions.take X'.path.length = X'.instructions := later₁.instructions_eq
  have selX : X'.instructions[0]? = some .select := by
    rw [← preX, List.getElem?_take_of_lt (by omega)]
    exact sel
  have adjX : X'.instructions[1]? = some .adjust := by
    rw [← preX, List.getElem?_take_of_lt (by omega)]
    exact front
  have pfree : ∀ i, ((R₂.extend B.suffix).retention.free i).val = (q₂.free (q₁.free i)).val := by
    intro i
    change (R₂.retention.free i).val = _
    rw [ret₂]
    change ((R₁.retention.compose q₂).free i).val = _
    rw [ret₁, plain.1]
    rfl
  have lateComp := Retention.composite_lateAddedAlong (R₂.extend B.suffix).retention pfree closed₂ quiet₂
    ins₂.2.2.1 selX adjX pass lateB hσB later₂ cnt₂ freshEq₂ lateAt
  -- the composite start ends with a restriction whenever the start of the prefix does
  obtain ⟨i₁, hi₁, no₁⟩ := headC
  obtain ⟨x, hxW, hxb, hxi, hdrop⟩ := Endpoint.position_at C.earlier hi₁
  have nox : ¬ x.instruction.Opens := by
    rw [hxi]
    exact no₁
  have lk₁ : q₁.LastKind := last₁ x hxW hxb nox
  obtain ⟨y, ys', hys, noY⟩ := suffix₁.head_not_opens rfl hdrop nox
  have atU : U.path[X'.path.length]? = some y := by
    have h := congrArg (fun l : List _ => l[0]?) hys
    simp only [List.getElem?_drop] at h
    simpa using h
  have atD : D.instructions[X'.path.length]? = some y.instruction := by
    have lt : X'.path.length < U.path.length := (List.getElem?_eq_some_iff.mp atU).1
    rw [← VV.expands, List.getElem?_append_left (by simpa [Endpoint.instructions] using lt)]
    simp [Endpoint.instructions, List.getElem?_map, atU]
  obtain ⟨x', hx'D, hx'b, hx'i, hdrop'⟩ := Endpoint.position_at (later₁.trans VV.earlier) atD
  have nox' : ¬ x'.instruction.Opens := by
    rw [hx'i]
    exact noY
  have lk₂ : q₂.LastKind := last₂ x' hx'D hx'b nox'
  -- the start of the smaller block passes the composite start by an operation which does not open
  obtain ⟨y₂, ys₂, hys₂, noY₂⟩ := suffix₂.head_not_opens rfl hdrop' nox'
  have atI' : I'.path[J.path.length]? = some y₂ := by
    have h := congrArg (fun l : List _ => l[0]?) hys₂
    simp only [List.getElem?_drop] at h
    simpa using h
  have headX : ∃ i, I'.instructions[J.path.length]? = some i ∧ ¬ i.Opens :=
    ⟨y₂.instruction, by simp [Endpoint.instructions, List.getElem?_map, atI'], noY₂⟩
  refine ⟨X', q₁, t₁, R₁, J, q₂, t₂, R₂, closed₁, ins₁, slots₁, ret₁, rclock₁, rep₁, closed₂, ins₂, slots₂,
    ret₂, rclock₂, rep₂, closedX, quietX, passX, ?_, aligned₁, aligned₂, lateComp, maps₁, maps₂, clock₁, clock₂,
    quiet₂, inputs₂, freshEq₂, headX, Retention.LastKind.trans lk₁ lk₂ _⟩
  have tend : Tendsto B.index atTop atTop := by
    have hB : StrictMono B.index :=
      closedB.strictMono.comp (Endpoint.indexAt_strictMono B.earlier)
    exact hB.tendsto_atTop
  filter_upwards [index₂, tend.eventually index₁] with a h₂ h₁
  rw [h₂, h₁]

#print axioms Retention.passesAdded_after
#print axioms Segment.replayed_on_block_suffix
#print axioms front_composite_aligned

end Hilbert16.CleanRoom
