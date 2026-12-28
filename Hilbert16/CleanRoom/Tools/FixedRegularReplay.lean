import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedPrefixReplay
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionChangeList
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.RetestGroupedLength
import Hilbert16.CleanRoom.Tools.RetestLiteralFactors
import Hilbert16.FlagSequences.ExponentTransport
/-! # The completed retest at an already matched initial chart

If the chronological replay continues the chosen initial chart,
regroup the suffix on that chart itself. Preserve its initial
retention and reference clock, and preserve the number of completed
changes. This supplies the fixed active boundary before the width
and thickness are computed. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K : Endpoint source}

namespace Retention

/-- The selected reference clock of an initial retest is its
actual original ancestor index. -/
theorem Starts.reference_clock {p : Retention X J} {s : ℕ → ℕ} (start : p.Starts s) :
    ∀ᶠ a in atTop, J.index a = X.index (s a) := by
  rcases start with ⟨eq,_,rfl⟩ | ⟨chron,_⟩
  · subst J
    exact Eventually.of_forall fun _ => rfl
  · exact chron.1.2.2.1

end Retention

namespace Segment

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Recover the active segment from a completed paired replay whose
actual earlier endpoint is the fixed matched start. -/
theorem replay_fixed_regular_start (B : Segment X X W) (plain : B.Plain)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length)
    (q : Retention X J) (t : ℕ → ℕ) (start : q.Starts t)
    (earlier : J.Earlier K) (align : J.path.length + W.path.length = K.path.length + X.path.length)
    (p : Retention W K) (s : ℕ → ℕ) (chron : p.chronological s) (insertion : p.sameInsertion q)
    (primitive : ∃ (g : Retention W.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    ∃ C : Segment X J K, C.retention = q ∧ C.clock = t ∧ C.changes.length = B.changes.length ∧
      (∀ c ∈ C.changes, c.Structural) ∧ 0 < C.shape.length ∧
      (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      (∀ᶠ a in atTop, C.index a = B.index (s a)) ∧
      p.AlongFree (fun x => C.input x = B.input (p.project x)) ∧
      C.literalFactors = B.literalFactors.map (Hilbert16.FlagSequences.extendScaleCoefficient C.retention.node) := by
  let old := B.earlier
  obtain ⟨g,u,prim,primitiveIns⟩ := primitive
  have pass := chron.2.1
  have stageW := chron.1
  obtain ⟨skip,bound,selected,steps⟩ := chron.2.2
  have full : p.StageReceipts skip := by
    apply List.Forall₂.imp _ steps
    rintro a b ⟨g,t,st,ins,step,_,_⟩
    exact ⟨g,t,st,ins,step⟩
  have lengthK : K.path.length = W.path.length + skip := by
    have eq := full.length_eq
    rw [List.length_drop] at eq
    by_cases hs : skip ≤ K.path.length
    · omega
    · have hskip : skip = 1 := by omega
      have first := selected hskip
      have lt := (List.getElem?_eq_some_iff.mp first).choose
      simp [Endpoint.instructions] at lt
      omega
  have lengthJ : J.path.length = X.path.length + skip := by omega
  have lenOld : X.path.length ≤ W.path.length := by
    have := congrArg List.length B.expands
    simp only [Endpoint.instructions,List.length_map,List.length_append] at this
    omega
  have lifted := full.lifted_instructions bound selected insertion.2.2.2.symm
    earlier.current.choose (Endpoint.inputAt_free earlier).choose.symm
  have suffix := List.forall₂_drop X.path.length lifted
  rw [← B.expands,List.drop_append_of_le_length (by simp [Endpoint.instructions]),
    List.drop_of_length_le (by simp [Endpoint.instructions]),List.nil_append] at suffix
  simp only [Endpoint.instructions,List.length_map,Nat.sub_self,List.drop_zero] at suffix
  rw [List.drop_drop,Nat.add_comm skip X.path.length,← lengthJ] at suffix
  obtain ⟨cs,flat,struct,shape,length,keep⟩ := Change.replay_lifted_list_length_general (source := source) (e := J.n-X.n) (M := J.m) (K := J.k) B.changes structural _ suffix
  have expands : J.instructions ++ cs.flatMap Change.instructions = K.instructions := by
    rw [flat,← earlier.instructions_eq]
    exact List.take_append_drop _ _
  let C : Segment X J K := {
    retention := q
    clock := t
    initial := start
    earlier := earlier
    sameFlag := earlier.current.choose.symm
    sameFree := (Endpoint.inputAt_free earlier).choose
    changes := cs
    expands := expands }
  have base := Retention.initial_matchesAlongFree prim primitiveIns bound selected
  have oldEq : X = W.atStep X.path.length := old.atStep_length.symm
  have newEq : J = K.atStep (X.path.length+skip) := by
    rw [← lengthJ]
    exact earlier.atStep_length.symm
  have along := full.maps_along_endpoints lengthK pass (full.count_at bound selected) base lenOld oldEq newEq old earlier q insertion
  have clock := start.reference_clock
  obtain ⟨mono,ancestor⟩ := Endpoint.ancestor_clock earlier
  have time : ∀ᶠ a in atTop, C.index a = B.index (s a) := by
    filter_upwards [mono.tendsto_atTop.eventually clock,stageW.2.2.1] with a ha hb
    apply X.history.strict.injective
    calc X.index (C.index a) = J.index (J.indexAt K earlier a) := ha.symm
      _ = K.index a := congrFun ancestor a
      _ = W.index (s a) := hb
      _ = X.index (B.index (s a)) := by rw [plain.index]; exact (congrFun (Endpoint.ancestor_clock old).2 (s a)).symm
  refine ⟨C,rfl,rfl,length,struct,shape ▸ active,keep,time,?_,?_⟩
  · intro V
    filter_upwards [along V] with a cmp free
    exact (cmp free).mono fun x eq => by rw [plain.input]; exact eq
  · have paired := full.literal_pairs old earlier insertion
    have rest := List.forall₂_drop X.path.length paired
    rw [← B.expands,List.drop_append_of_le_length (by simp [Endpoint.instructions]),
      List.drop_of_length_le (by simp [Endpoint.instructions]),List.nil_append] at rest
    simp only [Endpoint.instructions,List.length_map,Nat.sub_self,List.drop_zero] at rest
    rw [List.drop_drop,Nat.add_comm skip X.path.length,← lengthJ] at rest
    change List.Forall₂ (fun i j => j.literalExponents J.m =
      (i.literalExponents X.m).map (Hilbert16.FlagSequences.extendScaleCoefficient q.node))
      (B.changes.flatMap Change.instructions) (K.instructions.drop J.path.length) at rest
    have tail : K.instructions.drop J.path.length = C.changes.flatMap Change.instructions := by
      rw [← C.expands,← show J.instructions.length = J.path.length from List.length_map _,List.drop_left]
    rw [tail] at rest
    exact literal_pairs_flatMap q.node rest

#print axioms Retention.Starts.reference_clock
#print axioms replay_fixed_regular_start

end Segment
end Hilbert16.CleanRoom
