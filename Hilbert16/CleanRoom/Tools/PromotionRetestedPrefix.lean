import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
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
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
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
/-! # The matched physical prefix before the promotion lift

The original physical calculation has a structural prefix of
ordinary replacements. Retesting it on the enlarged flag gives
its actual matched initial ancestor, grouped structural changes,
and all added coordinate traces. The old and new input maps
commute locally on every admitted regime.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:233–269,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X U I : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- The actual matched retest of a dimension-preserving physical
prefix keeps every newly inserted position passive. Its input map
is valid along all admitted retained free inputs of the retest. -/
theorem matched_physical_prefix_with_factors (B : Segment X X U) (plain : B.Plain)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length) (dim : X.n = U.n)
    (ret : Retention U I) (clock : ℕ → ℕ) (starts : ret.LiteralStart clock)
    (enlarged : U.n+U.k < I.n+I.k) :
    ∃ (I₀ : Endpoint source) (G : Segment X I₀ I), I₀.n = I.n ∧ ret.sameInsertion G.retention ∧
      (∀ c ∈ G.changes, c.Structural) ∧ 0 < G.shape.length ∧
      (∀ j < I₀.n-X.n, ∀ sh ∈ G.shape, sh.keeps (.ordinary j) (.ordinary j)) ∧
      (∀ j ∉ range ret.position, ∃ l ∉ range G.retention.position,
        Change.preserves G.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) ∧
      (∀ᶠ a in atTop, G.index a = B.index (clock a)) ∧
      ret.AlongFree (fun x => G.input x = B.input (ret.project x)) ∧
      G.literalFactors = B.literalFactors.map (Hilbert16.FlagSequences.extendScaleCoefficient G.retention.node) ∧
      G.retention.LiteralStart G.clock := by
  rcases starts with ⟨eq,_,_⟩ | ⟨chron,forms,leading,primitive⟩
  · subst I
    omega
  obtain ⟨g,u,prim,primitiveIns⟩ := primitive
  have ppass := chron.2.1
  have stageU := chron.1
  obtain ⟨skip,bound,selected,steps⟩ := chron.2.2
  have fullReceipt : ret.StageReceipts skip := by
    apply List.Forall₂.imp _ steps
    rintro old new ⟨r,s,ss,si,st,_,_⟩
    exact ⟨r,s,ss,si,st⟩
  have fullLength : I.path.length = U.path.length + skip := by
    have eq := fullReceipt.length_eq
    rw [List.length_drop] at eq
    by_cases sh : skip ≤ I.path.length
    · omega
    · have hskip : skip = 1 := by omega
      have first := selected hskip
      have lt := (List.getElem?_eq_some_iff.mp first).choose
      simp [Endpoint.instructions] at lt
      omega
  have nonempty : 0 < (B.changes.flatMap Change.instructions).length := by
    generalize hc : B.changes = cs
    cases cs with
    | nil =>
      exfalso
      simp [Segment.shape,hc] at active
    | cons c cs =>
      have pos : 0 < c.instructions.length := by
        cases c <;> simp [Change.instructions,Replacement.regular,Replacement.thickness,
          Replacement.promotion,Replacement.withFresh,Replacement.system]
      simp only [List.flatMap_cons,List.length_append]
      omega
  have ha : X.path.length < U.path.length := by
    have eq := congrArg List.length B.expands
    simp only [List.length_append,Endpoint.instructions,List.length_map] at eq
    omega
  have pair := fullReceipt.adjacent ha
  rw [B.earlier.atStep_length] at pair
  obtain ⟨q,t,_,_,stage,ins,_,_,_⟩ := pair
  let I₀ := I.atStep (X.path.length+skip)
  let before : I₀.Earlier I := I.atStep_earlier _
  have len : I₀.path.length = X.path.length+skip := I.atStep_path_length (by omega)
  have receipt := fullReceipt.prefix B.earlier before ins len
  have sel : skip = 1 → I₀.instructions[0]? = some .select := by
    intro eq
    rw [← before.instructions_eq,List.getElem?_take_of_lt (by omega : 0 < I₀.path.length)]
    exact selected eq
  have qPrimitive : ∃ (g' : Retention X.first I₀.first) (u' : ℕ → ℕ),
      g'.Primitive u' ∧ q.sameInsertion g' := by
    rw [B.earlier.first_eq_RestrictionAncestorFields,before.first_eq_RestrictionAncestorFields]
    exact ⟨g,u,prim,primitiveIns.1.trans ins.1.symm,primitiveIns.2.1.trans ins.2.1.symm,
      primitiveIns.2.2.1,primitiveIns.2.2.2.trans ins.2.2.2.symm⟩
  obtain ⟨g',u',prim',ins'⟩ := qPrimitive
  have qchron := receipt.chronological_of_primitive stage ins.2.2.1 bound sel prim' ins'
  have start : q.LiteralStart t := Or.inr ⟨qchron,qchron.1.formulas,qchron.1.leading,g',u',prim',ins'⟩
  obtain ⟨cs,expands,struct',active',keep⟩ := restrictionChangesReplay source B ret q skip plain structural active
    ppass fullReceipt bound selected before len ins
  let G : Segment X I₀ I :=
    { retention := q
      clock := t
      initial := start.starts
      earlier := before
      sameFlag := before.current.choose.symm
      sameFree := (Endpoint.inputAt_free before).choose
      changes := cs
      expands := expands }
  let S : Segment U I I :=
    { retention := ret
      clock := clock
      initial := Or.inr ⟨(show ret.chronological clock from ⟨stageU,ppass,skip,bound,selected,steps⟩).general,forms,leading,
        Retention.firstCompared_of_primitive ⟨g,u,prim,primitiveIns⟩⟩
      earlier := Or.inl rfl
      sameFlag := rfl
      sameFree := rfl
      changes := []
      expands := by simp }
  have trace := Segment.replayed_addedTrace G S B.sameFree ppass ins struct' keep
  have oldDim : X.n ≤ I₀.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  have newDim : U.n ≤ I.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding ret.ordinary
  have count : I₀.n = I.n := by
    have added := ins.2.2.2
    change I₀.n-X.n = I.n-U.n at added
    omega
  have base := Retention.initial_matchesAlongFree prim primitiveIns bound selected
  have oldEq : X = U.atStep X.path.length := B.earlier.atStep_length.symm
  have newEq : I₀ = I.atStep (X.path.length+skip) := rfl
  have along := fullReceipt.maps_along_endpoints fullLength ppass (fullReceipt.count_at bound selected) base ha.le oldEq newEq B.earlier before q ins
  have time := Retention.SameStage.ancestor_clock stage stageU B.earlier before
  refine ⟨I₀,G,count,ins,struct',active',keep,trace,?_,?_,?_,start⟩
  · exact time.mono fun a h => by rw [plain.index]; exact h
  · intro W
    filter_upwards [along W] with a cmp free
    exact (cmp free).mono fun x hx => by rw [plain.input]; exact hx

  · have paired := fullReceipt.literal_pairs B.earlier before ins
    have rest := List.forall₂_drop X.path.length paired
    rw [← B.expands,List.drop_append_of_le_length (by simp [Endpoint.instructions]),
      List.drop_of_length_le (by simp [Endpoint.instructions]),List.nil_append] at rest
    simp only [Endpoint.instructions,List.length_map,Nat.sub_self,List.drop_zero] at rest
    rw [List.drop_drop,Nat.add_comm skip X.path.length,← len] at rest
    change List.Forall₂ (fun i j => j.literalExponents I₀.m =
      (i.literalExponents X.m).map (Hilbert16.FlagSequences.extendScaleCoefficient q.node))
      (B.changes.flatMap Change.instructions) (I.instructions.drop I₀.path.length) at rest
    have tail : I.instructions.drop I₀.path.length = G.changes.flatMap Change.instructions := by
      rw [← G.expands,← show I₀.instructions.length = I₀.path.length from List.length_map _,List.drop_left]
    rw [tail] at rest
    exact literal_pairs_flatMap q.node rest

/-- The matched physical prefix also supplies its input map and all passive traces. -/
theorem matched_physical_prefix (B : Segment X X U) (plain : B.Plain)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length) (dim : X.n = U.n)
    (ret : Retention U I) (clock : ℕ → ℕ) (starts : ret.LiteralStart clock)
    (enlarged : U.n+U.k < I.n+I.k) :
    ∃ (I₀ : Endpoint source) (G : Segment X I₀ I), I₀.n = I.n ∧ ret.sameInsertion G.retention ∧
      (∀ c ∈ G.changes, c.Structural) ∧ 0 < G.shape.length ∧
      (∀ j < I₀.n-X.n, ∀ sh ∈ G.shape, sh.keeps (.ordinary j) (.ordinary j)) ∧
      (∀ j ∉ range ret.position, ∃ l ∉ range G.retention.position,
        Change.preserves G.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) ∧
      (∀ᶠ a in atTop, G.index a = B.index (clock a)) ∧
      ret.AlongFree (fun x => G.input x = B.input (ret.project x)) := by
  obtain ⟨I₀,G,arity,ins,struct,active',keep,trace,time,along,_,_⟩ :=
    matched_physical_prefix_with_factors B plain structural active dim ret clock starts enlarged
  exact ⟨I₀,G,arity,ins,struct,active',keep,trace,time,along⟩

#print axioms matched_physical_prefix_with_factors
#print axioms matched_physical_prefix

end Hilbert16.CleanRoom.InductionCases
