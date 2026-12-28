import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionChangeList
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Tools.RetestLiteralFactors
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The initial ancestor of a retested completed block

The chronological comparison of the completed block supplies its
actual earlier retest, including the comparison of the earlier
prefix itself on the relative free room. Regroup its actual suffix
instructions in the original structural changes. Source:
`04-calculus.tex:1107–1137`, `05-elimination.tex:636–649,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X V K : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The matching ancestor has its own complete start receipt. Its
suffix agrees with the completed old block on every admitted regime
of the retained free room. -/
theorem replay_completed_prefix_with_alignment (B : Segment X X V) (plain : B.Plain)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length)
    (p : Retention V K) (s : ℕ → ℕ) (chron : p.chronological s)
    (primitive : ∃ (g : Retention V.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    ∃ (J : Endpoint source) (C : Segment X J K), p.sameInsertion C.retention ∧
      (∀ c ∈ C.changes, c.Structural) ∧
      (∀ j q, C.changes[j]? = some q → C.validChange j q) ∧
      0 < C.shape.length ∧
      (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      (∀ᶠ a in atTop, C.index a = B.index (s a)) ∧
      p.AlongFree (fun x => C.input x = B.input (p.project x)) ∧
      C.literalFactors = B.literalFactors.map (Hilbert16.FlagSequences.extendScaleCoefficient C.retention.node) ∧
      C.retention.chronological C.clock ∧
      ∃ skip, p.StageReceipts skip ∧ J.path.length = X.path.length+skip ∧ K.path.length = V.path.length+skip := by
  have old := B.earlier
  obtain ⟨g,u,prim,primitiveIns⟩ := primitive
  have ppass := chron.2.1
  have stageV := chron.1
  obtain ⟨skip,bound,selected,steps⟩ := chron.2.2
  have fullReceipt : p.StageReceipts skip := by
    apply List.Forall₂.imp _ steps
    rintro old new ⟨r,s,ss,si,st,_,_⟩
    exact ⟨r,s,ss,si,st⟩
  have fullLength : K.path.length = V.path.length + skip := by
    have eq := fullReceipt.length_eq
    rw [List.length_drop] at eq
    by_cases sh : skip ≤ K.path.length
    · omega
    · have : skip = 1 := by omega
      have first := selected this
      have lt := (List.getElem?_eq_some_iff.mp first).choose
      simp [Endpoint.instructions] at lt
      omega
  have nonempty : 0 < (B.changes.flatMap Change.instructions).length := by
    generalize hc : B.changes = cs
    cases cs with
    | nil => exfalso; simp [Segment.shape,hc] at active
    | cons c cs =>
      have pos : 0 < c.instructions.length := by
        cases c <;> simp [Change.instructions,Replacement.regular,Replacement.thickness,
          Replacement.promotion,Replacement.withFresh,Replacement.system]
      simp only [List.flatMap_cons,List.length_append]
      omega
  have ha : X.path.length < V.path.length := by
    have eq := congrArg List.length B.expands
    simp only [List.length_append,Endpoint.instructions,List.length_map] at eq
    omega
  have pair := fullReceipt.adjacent ha
  rw [old.atStep_length] at pair
  obtain ⟨q,t,_,_,stage,ins,_,_,_⟩ := pair
  let J := K.atStep (X.path.length+skip)
  let before : J.Earlier K := K.atStep_earlier _
  have length : J.path.length = X.path.length+skip := K.atStep_path_length (by omega)
  have receipt := fullReceipt.prefix old before ins length
  have selJ : skip = 1 → J.instructions[0]? = some .select := by
    intro eq
    rw [← before.instructions_eq,List.getElem?_take_of_lt (by omega : 0 < J.path.length)]
    exact selected eq
  have qPrimitive : ∃ (g' : Retention X.first J.first) (u' : ℕ → ℕ),
      g'.Primitive u' ∧ q.sameInsertion g' := by
    rw [old.first_eq_RestrictionAncestorFields,before.first_eq_RestrictionAncestorFields]
    exact ⟨g,u,prim,primitiveIns.1.trans ins.1.symm,primitiveIns.2.1.trans ins.2.1.symm,
      primitiveIns.2.2.1,primitiveIns.2.2.2.trans ins.2.2.2.symm⟩
  obtain ⟨g',u',prim',ins'⟩ := qPrimitive
  have qchron := receipt.chronological_of_primitive stage ins.2.2.1 bound selJ prim' ins'
  have starts := Retention.Starts.of_ancestor ins old before qchron ⟨g,u,prim,primitiveIns⟩
  obtain ⟨cs,expands,struct',active',keep⟩ := InductionCases.restrictionChangesReplay source B p q skip plain
    structural active ppass fullReceipt bound selected before length ins
  let C : Segment X J K :=
    { retention := q
      clock := t
      initial := starts
      earlier := before
      sameFlag := before.current.choose.symm
      sameFree := (Endpoint.inputAt_free before).choose
      changes := cs
      expands := expands }
  have base := Retention.initial_matchesAlongFree prim primitiveIns bound selected
  have oldEq : X = V.atStep X.path.length := old.atStep_length.symm
  have newEq : J = K.atStep (X.path.length+skip) := by
    rw [← length]
    exact before.atStep_length.symm
  have along := fullReceipt.maps_along_endpoints fullLength ppass (fullReceipt.count_at bound selected) base ha.le oldEq newEq old before q ins
  have time := Retention.SameStage.ancestor_clock stage stageV old before
  refine ⟨J,C,ins,struct',fun j c hc => C.validChange_of_structural j c (struct' c (List.mem_of_getElem? hc)),
    active',keep,?_,?_,?_,qchron,skip,fullReceipt,length,fullLength⟩
  · rw [plain.index]
    exact time
  · intro W
    filter_upwards [along W] with a cmp free
    refine (cmp free).mono fun x equal => ?_
    rw [plain.input]
    exact equal
  · have paired := fullReceipt.literal_pairs old before ins
    have suffix := List.forall₂_drop X.path.length paired
    rw [← B.expands,List.drop_append_of_le_length (by simp [Endpoint.instructions]),
      List.drop_of_length_le (by simp [Endpoint.instructions]),List.nil_append] at suffix
    simp only [Endpoint.instructions,List.length_map,Nat.sub_self,List.drop_zero] at suffix
    rw [List.drop_drop,Nat.add_comm skip X.path.length,← length] at suffix
    change List.Forall₂ (fun i j => j.literalExponents J.m =
      (i.literalExponents X.m).map (Hilbert16.FlagSequences.extendScaleCoefficient q.node))
      (B.changes.flatMap Change.instructions) (K.instructions.drop J.path.length) at suffix
    have tail : K.instructions.drop J.path.length = C.changes.flatMap Change.instructions := by
      rw [← C.expands,← show J.instructions.length = J.path.length from List.length_map _,List.drop_left]
    rw [tail] at suffix
    exact literal_pairs_flatMap q.node suffix

/-- The original comparison with its literal factor inventory. -/
theorem replay_completed_prefix_with_factors (B : Segment X X V) (plain : B.Plain)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length)
    (p : Retention V K) (s : ℕ → ℕ) (chron : p.chronological s)
    (primitive : ∃ (g : Retention V.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    ∃ (J : Endpoint source) (C : Segment X J K), p.sameInsertion C.retention ∧
      (∀ c ∈ C.changes, c.Structural) ∧
      (∀ j q, C.changes[j]? = some q → C.validChange j q) ∧
      0 < C.shape.length ∧
      (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      (∀ᶠ a in atTop, C.index a = B.index (s a)) ∧
      p.AlongFree (fun x => C.input x = B.input (p.project x)) ∧
      C.literalFactors = B.literalFactors.map (Hilbert16.FlagSequences.extendScaleCoefficient C.retention.node) := by
  obtain ⟨J,C,ins,structural',valid,active',keep,clock,maps,literal,_⟩ :=
    B.replay_completed_prefix_with_alignment plain structural active p s chron primitive
  exact ⟨J,C,ins,structural',valid,active',keep,clock,maps,literal⟩

#print axioms replay_completed_prefix_with_alignment

/-- The same chronological replay with its actual structural list. -/
theorem replay_completed_structural_prefix (B : Segment X X V) (plain : B.Plain)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length)
    (p : Retention V K) (s : ℕ → ℕ) (chron : p.chronological s)
    (primitive : ∃ (g : Retention V.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    ∃ (J : Endpoint source) (C : Segment X J K), p.sameInsertion C.retention ∧
      (∀ c ∈ C.changes, c.Structural) ∧
      (∀ j q, C.changes[j]? = some q → C.validChange j q) ∧
      0 < C.shape.length ∧
      (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      (∀ᶠ a in atTop, C.index a = B.index (s a)) ∧
      p.AlongFree (fun x => C.input x = B.input (p.project x)) := by
  obtain ⟨J,C,ins,structural',valid,active',keep,clock,maps,_⟩ :=
    B.replay_completed_prefix_with_factors plain structural active p s chron primitive
  exact ⟨J,C,ins,structural',valid,active',keep,clock,maps⟩

#print axioms replay_completed_prefix_with_factors

/-- The same chronological replay with its structural admission tests. -/
theorem replay_completed_prefix (B : Segment X X V) (plain : B.Plain)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length)
    (p : Retention V K) (s : ℕ → ℕ) (chron : p.chronological s)
    (primitive : ∃ (g : Retention V.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    ∃ (J : Endpoint source) (C : Segment X J K), p.sameInsertion C.retention ∧
      (∀ j q, C.changes[j]? = some q → C.validChange j q) ∧
      0 < C.shape.length ∧
      (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      (∀ᶠ a in atTop, C.index a = B.index (s a)) ∧
      p.AlongFree (fun x => C.input x = B.input (p.project x)) := by
  obtain ⟨J,C,ins,_,valid,active',keep,clock,maps⟩ :=
    B.replay_completed_structural_prefix plain structural active p s chron primitive
  exact ⟨J,C,ins,valid,active',keep,clock,maps⟩

#print axioms replay_completed_structural_prefix

#print axioms replay_completed_prefix

end Hilbert16.CleanRoom.Segment
