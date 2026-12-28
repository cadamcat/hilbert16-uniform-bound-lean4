import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.ClosedAncestorLast
import Hilbert16.CleanRoom.Tools.ClosedBlocks
import Hilbert16.CleanRoom.Tools.ClosedCount
import Hilbert16.CleanRoom.Tools.ClosedGrouping
import Hilbert16.CleanRoom.Tools.ClosedMatchedPrefix
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedReplay
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.CutTrace
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.FrontNormalization
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.StageBlockClosed
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.FlagSequences.ExponentTransport
/-! # The block of a closed start between two earlier stages, with cuts

A block whose start is a strict closed start, whose quiet cuts may stand
between its pairs, has at every earlier stage of its chart a closed comparison
at the partner stage of its start. For two earlier charts `Y` and `U` of the
chart, where `U` continues `Y` by a list of changes, the start contains the
replay of this list between its stages at `Y` and at `U`: it is read off the
closed comparison at `U`, which replays the plain calculation from `Y` to `U`
change by change, with quiet changes between, selections or cuts. This part of
the start is an active block of `Y` on a closed start, and it carries the
extended literal factors of the old changes.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,302–318,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Retention

set_option maxHeartbeats 4000000 in
/-- `Closed.replayed_blocks`, together with the late part of the closed pairing
from the two partner stages on. -/
theorem Closed.replayed_blocks_suffix {E K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}
    (here : p.FrontStage s) (pairs : ClosedPairs p s true true E.path K.path)
    {X I : Endpoint source} (B : Segment X I E) :
    ∃ (J : Endpoint source) (later : J.Earlier K) (q : Retention I J) (t : ℕ → ℕ),
      q.Closed t ∧ q.FrontRoom ∧ p.sameInsertion q ∧ p.SlotsAlong q ∧
      (∀ᶠ a in atTop, t (J.indexAt K later a) = I.indexAt E B.earlier (s a)) ∧
      (p.AlongFree fun z => q.project (J.inputAt K later z) = I.inputAt E B.earlier (p.project z)) ∧
      (p.NoQuietStores → q.NoQuietStores) ∧
      (∀ x ∈ E.path, x.before = I → ¬ x.instruction.Opens → q.LastKind) ∧
      ClosedPairs p s false true (E.path.drop I.path.length) (K.path.drop J.path.length) ∧
      ∀ {u : ℕ → ℕ}, (B.retention.compose q).Starts (B.clock ∘ u) →
        ∃ C : Segment X J K, C.retention = B.retention.compose q ∧ C.clock = B.clock ∘ u ∧
          C.earlier = later ∧ p.ReplayedBy s q B C := by
  obtain ⟨J, later, q, t, closed, room, ins, slots, clock, maps, suffix, quiet, last⟩ :=
    Closed.ancestor_last here pairs B.earlier
  obtain ⟨xbs, ybs, hxs, hys, lx, pp⟩ := ClosedPairs.blocks (xs₀ := E.path) (ys₀ := K.path)
    (R := fun x y => x ∈ E.path ∧ y ∈ K.path ∧ p.StepPair s x y)
    (Q := fun y => y ∈ K.path ∧ p.quietWithNames y.instruction)
    (fun x hx y hy g t cl rm st nm => ⟨hx, hy, g, t, cl, rm, st, nm⟩) (fun y hy q => ⟨hy, q⟩)
    _ B.changes le_rfl (List.drop_subset _ _) (List.drop_subset _ _) suffix
    B.suffix_instructions
  obtain ⟨ds, ly, rp⟩ := replay_blocks (e := K.n-E.n) (M := J.m) (K := J.k) q.free
    Position.instruction Position.instruction
    (fun x y r => by
      obtain ⟨hx, hy, _, _, _, _, st, nm⟩ := r
      exact st.lifted hx hy later nm)
    (fun y r => r.2.quietIn r.1 later) pp
  have spelled : ∀ dy ∈ ds.zip ybs, dy.2.map Position.instruction = dy.1.instructions := by
    intro dy hdy
    rcases rp.target_mem dy hdy with qd | ⟨_, _, r⟩
    · exact qd.2.1
    · exact r.2.2.1
  have build : ds.flatMap Change.instructions = K.instructions.drop J.path.length := by
    rw [flatMap_of_zip Change.instructions Position.instruction ds ybs ly spelled, ← hys,
      Endpoint.instructions, List.map_drop]
  have expands : J.instructions ++ ds.flatMap Change.instructions = K.instructions := by
    rw [build, ← later.instructions_eq, List.take_append_drop]
  refine ⟨J, later, q, t, closed, room, ins, slots, clock, maps, quiet rfl, last rfl, suffix,
    fun {u} start => ?_⟩
  let flags : K.m = J.m := later.current.choose
  let free : J.k = K.k := (Endpoint.inputAt_free later).choose
  exact ⟨{ retention := B.retention.compose q
           clock := B.clock ∘ u
           initial := start
           earlier := later
           sameFlag := flags.symm
           sameFree := free
           changes := ds
           expands := expands }, rfl, rfl, rfl, replayedBy_of_blocks hxs hys lx ly rp⟩

end Retention

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The part of a closed start between its stages at two earlier charts, read
off a given closed comparison of the second chart with an earlier chart of the
start, is an active block of the first one on a closed start which ends at that
chart. Its changes replay the changes between the two charts one by one, with
quiet changes between, and carry the extended literal factors of the old ones. -/
theorem Segment.closed_block_cut_at {Z I V : Endpoint source} {B : Segment Z I V}
    {Y U : Endpoint source} (hY : Y.Earlier U) (hU : U.Earlier Z)
    (cs : List (Change Y.m Y.k)) (expands : Y.instructions ++ cs.flatMap Change.instructions = U.instructions)
    {W' : Endpoint source} (before : W'.Earlier I) (g : Retention U W') (s : ℕ → ℕ) (closedG : g.Closed s)
    (roomG : g.FrontRoom) (insG : B.retention.sameInsertion g) (slotsG : B.retention.SlotsAlong g)
    (clockG : ∀ᶠ a in atTop, s (W'.indexAt I before a) = U.indexAt Z hU (B.clock a))
    (mapsG : B.retention.AlongFree fun z => g.project (W'.inputAt I before z) = U.inputAt Z hU (B.retention.project z))
    (quietG' : g.NoQuietStores) :
    ∃ (W : Endpoint source) (Q : Segment Y W W') (t : ℕ → ℕ),
      Q.clock = t ∧ Q.retention.Closed t ∧ Q.retention.NoQuietStores ∧
      B.retention.sameInsertion Q.retention ∧ B.retention.SlotsAlong Q.retention ∧
      (∀ᶠ a in atTop, t (W.indexAt I (Q.earlier.trans before) a) = Y.indexAt Z (hY.trans hU) (B.clock a)) ∧
      Retention.PairedPaths (LiftedReplay source (W'.n - U.n) Q.retention.free) Change.Quiet cs Q.changes ∧
      (W'.instructions.drop W.path.length).flatMap (Instruction.literalExponents W.m) =
        ((U.instructions.drop Y.path.length).flatMap (Instruction.literalExponents Y.m)).map
          (Hilbert16.FlagSequences.extendScaleCoefficient Q.retention.node) ∧
      g.sameInsertion Q.retention ∧
      (g.AlongFree fun z => Q.retention.project (W.inputAt W' Q.earlier z) = Y.inputAt U hY (g.project z)) ∧
      Q.retention.CutTrace g (cs.flatMap Change.instructions) (Q.changes.flatMap Change.instructions) ∧
      (∀ x ∈ U.path, x.before = Y → ¬ x.instruction.Opens → Q.retention.LastKind) := by
  obtain ⟨hereG, pairsG⟩ := closedG.frontStage_pairs
  obtain ⟨hm, hk⟩ := hY.counts
  let B₀ : Segment Y Y U :=
    { retention := Retention.identity Y, clock := id, initial := Or.inl ⟨rfl, HEq.rfl, rfl⟩,
      earlier := hY, sameFlag := hm, sameFree := hk, changes := cs, expands := expands }
  obtain ⟨W, later, q, t, closedQ, _, insQ, slotsQ, clockQ, mapsQ, quietQ, lastQ, suffixQ, build⟩ :=
    Retention.Closed.replayed_blocks_suffix hereG pairsG B₀
  have startQ : (B₀.retention.compose q).Starts (B₀.clock ∘ t) := closedQ.starts
  obtain ⟨C, hret, hclock, _, rep⟩ := build startQ
  have hq : C.retention = q := hret
  have ht : C.clock = t := hclock
  have quietC : C.retention.NoQuietStores := by rw [hq]; exact quietQ quietG'
  have closedC : C.retention.Closed C.clock := by rw [hq, ht]; exact closedQ
  have insBC : B.retention.sameInsertion C.retention := by
    rw [hq]; exact Retention.sameInsertion_trans insG insQ
  obtain ⟨σ, along⟩ := rep
  have paired : Retention.PairedPaths (LiftedReplay source (W'.n - U.n) C.retention.free) Change.Quiet
      cs C.changes := by
    have h := along.2.2.2.1 B₀.changes.length le_rfl
    rw [along.2.1, List.take_length, List.take_length] at h
    rw [hq]
    exact h
  have literal : (W'.instructions.drop W.path.length).flatMap (Instruction.literalExponents W.m) =
      ((U.instructions.drop Y.path.length).flatMap (Instruction.literalExponents Y.m)).map
        (Hilbert16.FlagSequences.extendScaleCoefficient C.retention.node) := by
    have lit := along.literalFactors insQ quietG'
    have d₁ : W'.instructions.drop W.path.length = C.changes.flatMap Change.instructions := by
      rw [← C.expands, show W.path.length = W.instructions.length by simp [Endpoint.instructions],
        List.drop_left]
    have d₂ : U.instructions.drop Y.path.length = cs.flatMap Change.instructions := by
      rw [← expands, show Y.path.length = Y.instructions.length by simp [Endpoint.instructions],
        List.drop_left]
    rw [d₁, d₂, hq]
    exact lit
  refine ⟨W, C, t, ht, ht ▸ closedC, quietC, insBC, ?_, ?_, paired, literal,
    by rw [hq]; exact insQ, ?_, ?_, by rw [hq]; exact lastQ⟩
  · rw [hq]
    exact slotsG.trans slotsQ
  · have tend : Tendsto (W'.indexAt I before) atTop atTop :=
      (Endpoint.indexAt_strictMono before).tendsto_atTop
    filter_upwards [tend.eventually clockQ, clockG] with a h₁ h₂
    rw [Endpoint.indexAt_trans later before, Endpoint.indexAt_trans hY hU]
    simp only [Function.comp_apply]
    rw [h₁, h₂]
  · rw [hq]
    exact mapsQ
  · have hd : Y.d = W.d := closedQ.count (quietQ quietG')
    have e₁ : (U.path.drop Y.path.length).map Position.instruction = cs.flatMap Change.instructions := by
      have h₁ : (U.path.drop Y.path.length).map Position.instruction = U.instructions.drop Y.path.length := by
        rw [Endpoint.instructions, List.map_drop]
      rw [h₁, ← expands, show Y.path.length = Y.instructions.length by simp [Endpoint.instructions],
        List.drop_left]
    have e₂ : (W'.path.drop W.path.length).map Position.instruction = C.changes.flatMap Change.instructions := by
      have h₂ : (W'.path.drop W.path.length).map Position.instruction = W'.instructions.drop W.path.length := by
        rw [Endpoint.instructions, List.map_drop]
      rw [h₂, ← C.expands, show W.path.length = W.instructions.length by simp [Endpoint.instructions],
        List.drop_left]
    have tr := (Retention.ClosedPairs.cutTrace hereG quietG' suffixQ Y W hY later rfl rfl hd).2 q insQ
    rw [e₁, e₂] at tr
    rw [hq]
    exact tr

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The part of a closed start between its stages at two earlier charts is an
active block of the first one on a closed start, whose changes replay the
changes between the two charts one by one, with quiet changes between, and
carry the extended literal factors of the old ones. The closed comparison at
the second chart carries the block, and the block is read off it as a replay of
the old operations with quiet selections and cuts, each before an old operation
which opens or at the end. -/
theorem Segment.closed_block_cut {Z I V : Endpoint source} {B : Segment Z I V}
    (closed : B.retention.Closed B.clock) (quiet : B.retention.NoQuietStores)
    {Y U : Endpoint source} (hY : Y.Earlier U) (hU : U.Earlier Z)
    (cs : List (Change Y.m Y.k)) (expands : Y.instructions ++ cs.flatMap Change.instructions = U.instructions) :
    ∃ (W W' : Endpoint source) (hW' : W'.Earlier I) (Q : Segment Y W W') (t : ℕ → ℕ),
      Q.clock = t ∧ Q.retention.Closed t ∧ Q.retention.NoQuietStores ∧
      B.retention.sameInsertion Q.retention ∧ B.retention.SlotsAlong Q.retention ∧
      (∀ᶠ a in atTop, t (W.indexAt I (Q.earlier.trans hW') a) = Y.indexAt Z (hY.trans hU) (B.clock a)) ∧
      Retention.PairedPaths (LiftedReplay source (W'.n - U.n) Q.retention.free) Change.Quiet cs Q.changes ∧
      (W'.instructions.drop W.path.length).flatMap (Instruction.literalExponents W.m) =
        ((U.instructions.drop Y.path.length).flatMap (Instruction.literalExponents Y.m)).map
          (Hilbert16.FlagSequences.extendScaleCoefficient Q.retention.node) ∧
      ∃ (g : Retention U W') (s : ℕ → ℕ), g.Closed s ∧ g.NoQuietStores ∧ g.FrontRoom ∧
        B.retention.sameInsertion g ∧ B.retention.SlotsAlong g ∧ g.sameInsertion Q.retention ∧
        (∀ᶠ a in atTop, s (W'.indexAt I hW' a) = U.indexAt Z hU (B.clock a)) ∧
        (B.retention.AlongFree fun z => g.project (W'.inputAt I hW' z) = U.inputAt Z hU (B.retention.project z)) ∧
        (g.AlongFree fun z => Q.retention.project (W.inputAt W' Q.earlier z) = Y.inputAt U hY (g.project z)) ∧
        Q.retention.CutTrace g (cs.flatMap Change.instructions) (Q.changes.flatMap Change.instructions) := by
  obtain ⟨here, pairs⟩ := closed.frontStage_pairs
  obtain ⟨W', before, g, s, closedG, roomG, insG, slotsG, clockG, mapsG, _, quietG⟩ :=
    Retention.Closed.ancestor here pairs hU
  have quietG' : g.NoQuietStores := quietG rfl quiet
  obtain ⟨W, Q, t, ht, closedQ, quietQ, insQ, slotsQ, clockQ, paired, literal, gins, galong, trace, _⟩ :=
    Segment.closed_block_cut_at hY hU cs expands before g s closedG roomG insG slotsG clockG mapsG quietG'
  exact ⟨W, W', before, Q, t, ht, closedQ, quietQ, insQ, slotsQ, clockQ, paired, literal,
    g, s, closedG, quietG', roomG, insG, slotsG, gins, clockG, mapsG, galong, trace⟩

#print axioms Retention.Closed.replayed_blocks_suffix
#print axioms Segment.closed_block_cut_at
#print axioms Segment.closed_block_cut

end Hilbert16.CleanRoom
