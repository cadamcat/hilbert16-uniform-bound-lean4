import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.ClosedCount
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontCore
import Hilbert16.CleanRoom.Tools.ClosedFrontIdentity
import Hilbert16.CleanRoom.Tools.ClosedFrontReplayed
import Hilbert16.CleanRoom.Tools.ClosedFrontStages
import Hilbert16.CleanRoom.Tools.ClosedMatchedPrefix
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.PaddedClosedTrace
import Hilbert16.CleanRoom.Tools.PaddedThicknessReaders
import Hilbert16.CleanRoom.Tools.PaddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.FlagSequences.ExponentTransport
/-! # The block of a closed start between two earlier stages

A block whose start is a strict closed start with quiet cuts in front has, at
every earlier stage of its chart, a closed comparison of the same form at the
partner stage of its start. For two earlier charts `Y` and `U` of the chart,
where `U` continues `Y` by a list of changes, the start contains the replay
of this list between its stages at `Y` and at `U`: it is read off the closed
comparison at `U`, which replays the plain calculation from `Y` to `U` change
by change, with quiet selection changes between. This part of the start is
an active block of `Y`, whose start is the closed comparison at `Y` and which
retests the stages of `Y` in the closed form.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,302–318,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Slots read along two successive comparisons are read along their
composite. -/
theorem Retention.SlotsAlong.trans {X D X' I X'' J : Endpoint source} {p : Retention X D}
    {q : Retention X' I} {r : Retention X'' J} (hpq : p.SlotsAlong q) (hqr : q.SlotsAlong r) :
    p.SlotsAlong r := by
  intro i
  obtain ⟨j, hj, ej⟩ := hqr i
  obtain ⟨l, hl, el⟩ := hpq j
  exact ⟨l, hl.trans hj, el.trans ej⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The part of a strict closed start with quiet cuts in front between its
stages at two earlier charts is an active block of the first one. Its start
is the closed comparison at the first chart, it retests the stages of that
chart in the closed form, and its changes replay the changes between the two
charts one by one, with quiet selection changes between, so that they carry
the extended literal factors of the old ones. The closed comparison at the
second chart carries the block; without cuts among the old changes, the block
replays them with quiet selections and passes the added inputs. -/
theorem Segment.closed_block {Z I V : Endpoint source} {B : Segment Z I V}
    (closed : B.retention.ClosedFront B.clock) (quiet : B.retention.NoQuietStores)
    (corrections : B.CorrectionsKeepAdded)
    {Y U : Endpoint source} (hY : Y.Earlier U) (hU : U.Earlier Z)
    (cs : List (Change Y.m Y.k)) (expands : Y.instructions ++ cs.flatMap Change.instructions = U.instructions) :
    ∃ (W W' : Endpoint source) (hW' : W'.Earlier I) (Q : Segment Y W W') (t : ℕ → ℕ),
      Q.clock = t ∧ Q.RetestsStagesClosed ∧ Q.retention.ClosedFront t ∧ Q.retention.NoQuietStores ∧
      B.retention.sameInsertion Q.retention ∧ B.retention.SlotsAlong Q.retention ∧
      (∀ᶠ a in atTop, t (W.indexAt I (Q.earlier.trans hW') a) = Y.indexAt Z (hY.trans hU) (B.clock a)) ∧
      Retention.PairedPaths (LiftedReplay source (W'.n - U.n) Q.retention.free)
        (fun c => c.Quiet ∧ ∀ i ∈ c.instructions, ¬ i.IsCut) cs Q.changes ∧
      (W'.instructions.drop W.path.length).flatMap (Instruction.literalExponents W.m) =
        ((U.instructions.drop Y.path.length).flatMap (Instruction.literalExponents Y.m)).map
          (Hilbert16.FlagSequences.extendScaleCoefficient Q.retention.node) ∧
      ∃ (g : Retention U W') (s : ℕ → ℕ), g.ClosedFront s ∧ g.NoQuietStores ∧ g.FrontRoom ∧
        B.retention.sameInsertion g ∧ B.retention.SlotsAlong g ∧ g.sameInsertion Q.retention ∧
        (∀ᶠ a in atTop, s (W'.indexAt I hW' a) = U.indexAt Z hU (B.clock a)) ∧
        (B.retention.AlongFree fun z => g.project (W'.inputAt I hW' z) = U.inputAt Z hU (B.retention.project z)) ∧
        (g.AlongFree fun z => Q.retention.project (W.inputAt W' Q.earlier z) = Y.inputAt U hY (g.project z)) ∧
        ((∀ i ∈ cs.flatMap Change.instructions, ¬ i.IsCut) →
          Q.retention.PaddedTrace g (cs.flatMap Change.instructions) (Q.changes.flatMap Change.instructions) ∧
          W.PassesAdded W' Q.earlier (W.n - Y.n) Q.retention.freshFree) := by
  obtain ⟨here, pairs⟩ := closed.frontStage_pairs
  obtain ⟨W', before, g, s, closedG, roomG, insG, slotsG, clockG, mapsG, _, quietG⟩ :=
    Retention.ClosedFront.ancestor here pairs hU
  have quietG' : g.NoQuietStores := quietG rfl quiet
  obtain ⟨hereG, pairsG⟩ := closedG.frontStage_pairs
  obtain ⟨hm, hk⟩ := hY.counts
  let B₀ : Segment Y Y U :=
    { retention := Retention.identity Y, clock := id, initial := Or.inl ⟨rfl, HEq.rfl, rfl⟩,
      earlier := hY, sameFlag := hm, sameFree := hk, changes := cs, expands := expands }
  obtain ⟨W, later, q, t, closedQ, _, insQ, slotsQ, clockQ, mapsQ, quietQ, suffixQ, build⟩ :=
    Retention.ClosedFront.replayed_blocks hereG pairsG B₀
  have startQ : (B₀.retention.compose q).Starts (B₀.clock ∘ t) := closedQ.toClosed.starts
  obtain ⟨C, hret, hclock, _, rep, pp⟩ := build startQ
  have hq : C.retention = q := hret
  have ht : C.clock = t := hclock
  have quietC : C.retention.NoQuietStores := by rw [hq]; exact quietQ quietG'
  have closedC : C.retention.ClosedFront C.clock := by rw [hq, ht]; exact closedQ
  have insBC : B.retention.sameInsertion C.retention := by
    rw [hq]; exact Retention.sameInsertion_trans insG insQ
  have stagesC : C.RetestsStagesClosed :=
    C.retestsStagesClosed_of_closedFront closedC quietC
      (corrections.prefix (Q := C) (later.trans before) (hY.trans hU) insBC)
  have literal : (W'.instructions.drop W.path.length).flatMap (Instruction.literalExponents W.m) =
      ((U.instructions.drop Y.path.length).flatMap (Instruction.literalExponents Y.m)).map
        (Hilbert16.FlagSequences.extendScaleCoefficient C.retention.node) := by
    obtain ⟨σ, along⟩ := rep
    have lit := along.literalFactors insQ quietG'
    have d₁ : W'.instructions.drop W.path.length = C.changes.flatMap Change.instructions := by
      rw [← C.expands, show W.path.length = W.instructions.length by simp [Endpoint.instructions],
        List.drop_left]
    have d₂ : U.instructions.drop Y.path.length = cs.flatMap Change.instructions := by
      rw [← expands, show Y.path.length = Y.instructions.length by simp [Endpoint.instructions],
        List.drop_left]
    rw [d₁, d₂, hq]
    exact lit
  refine ⟨W, W', before, C, t, ht, stagesC, ht ▸ closedC, quietC, insBC, ?_, ?_, ?_, literal,
    g, s, closedG, quietG', roomG, insG, slotsG, by rw [hq]; exact insQ, clockG, mapsG, ?_, ?_⟩
  · rw [hq]
    exact slotsG.trans slotsQ
  · have tend : Tendsto (W'.indexAt I before) atTop atTop :=
      (Endpoint.indexAt_strictMono before).tendsto_atTop
    filter_upwards [tend.eventually clockQ, clockG] with a h₁ h₂
    rw [Endpoint.indexAt_trans later before, Endpoint.indexAt_trans hY hU]
    simp only [Function.comp_apply]
    rw [h₁, h₂]
  · rw [hq]
    exact pp
  · rw [hq]
    exact mapsQ
  · intro nocut
    have hd : Y.d = W.d := closedQ.toClosed.count (quietQ quietG')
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
    have nocut' : ∀ x ∈ U.path.drop Y.path.length, ¬ x.instruction.IsCut := by
      intro x hx
      apply nocut
      rw [← e₁]
      exact List.mem_map_of_mem hx
    have tr := (Retention.ClosedPairsFront.paddedTrace hereG quietG' suffixQ Y W hY later rfl rfl nocut' hd).2 q insQ
    rw [e₁, e₂] at tr
    have insq : B.retention.sameInsertion q := Retention.sameInsertion_trans insG insQ
    have fresh : q.freshFree = B.retention.freshFree :=
      fresh_eq_of_heq (hY.trans hU).counts.2 (later.trans before).counts.2 insq.2.1
    have size : W.n - Y.n = I.n - Z.n := insq.2.2.2
    rw [hq]
    refine ⟨tr, tr.passesAdded fun c read a => ?_⟩
    rw [fresh, size]
    exact corrections.at_earlier before read a

#print axioms Retention.SlotsAlong.trans
#print axioms Segment.closed_block

end Hilbert16.CleanRoom
