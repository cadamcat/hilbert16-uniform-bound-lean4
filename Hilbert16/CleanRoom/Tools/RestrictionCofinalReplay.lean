import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.RestrictionCofinalAssembly
import Hilbert16.CleanRoom.Tools.RestrictionDescent
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionProof
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionReplayIdentity
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.Retest.PrefixSupport
/-! # Exact restriction using a cofinal matched structural prefix -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y I J E : Endpoint source}

/-- Group the matched structural instructions of the prefix into
their actual changes. Regular and block changes include their
independent passive coordinates, stores and selected solve. The
first extra ordinary block is retained at each structural change. -/
def RestrictionChangesReplay (source : RootCertificate P A) : Prop :=
  ∀ {X Y I J : Endpoint source} (B : Segment X X Y)
    (p : Retention Y J) (q : Retention X I) (skip : ℕ),
    B.Plain → (∀ c ∈ B.changes, c.Structural) → 0 < B.shape.length →
    p.Passive → p.StageReceipts skip → skip ≤ 1 → (skip = 1 → J.instructions[0]? = some .select) → I.Earlier J →
    I.path.length = X.path.length + skip → p.sameInsertion q →
    ∃ cs : List (Change I.m I.k), I.instructions ++ cs.flatMap Change.instructions = J.instructions ∧
      (∀ c ∈ cs, c.Structural) ∧ 0 < (cs.filterMap Change.shape).length ∧
      ∀ a < I.n-X.n, ∀ sh ∈ cs.filterMap Change.shape, sh.keeps (.ordinary a) (.ordinary a)

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Once the matched instructions have been grouped, their exact
comparison at the initial ancestor and their suffix maps are recovered
from the actual chronological receipt. A final selection and cut
then give all exact-output fields. -/
theorem exact_restriction_of_changes (replay : RestrictionChangesReplay source)
    (B : Segment X X Y) (S : Segment Y J E)
    (plain : B.Plain) (hb : B.Hits)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length)
    (hs : S.Hits) (literal : S.retention.LiteralStart S.clock)
    (valid : ∀ j c, S.changes[j]? = some c → S.validChange j c)
    (dim : Y.n ≤ X.n) (dim' : E.n ≤ Y.n) (i : Fin (X.d+1))
    (zero : (E.slots (S.outputSlot (B.outputSlot i hb.slots) hs.slots)).core.tree.array.IsZero)
    (through : Y.history.Through → E.history.Through) : ExactOutput X i := by
  rcases literal with unchanged | ⟨chron,forms,leading,primitive⟩
  · exact Segment.exact_prepend_identity_start B S plain hb hs unchanged
      (fun j c hc => B.validChange_of_structural j c (structural c (List.mem_of_getElem? hc)))
      valid dim dim' i zero
  · let p := S.retention
    have countY := chron.count
    have old := B.earlier
    obtain ⟨g,u,prim,primitiveIns⟩ := primitive
    have ppass := chron.2.1
    have stageY := chron.1
    obtain ⟨skip,bound,selected,steps⟩ := chron.2.2
    have fullReceipt : p.StageReceipts skip := by
      apply List.Forall₂.imp _ steps
      rintro old new ⟨r,s,ss,si,st,_,_⟩
      exact ⟨r,s,ss,si,st⟩
    have fullLength : J.path.length = Y.path.length + skip := by
      have eq := fullReceipt.length_eq
      rw [List.length_drop] at eq
      by_cases sh : skip ≤ J.path.length
      · omega
      · have : skip = 1 := by omega
        have first := selected this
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
    have ha : X.path.length < Y.path.length := by
      have eq := congrArg List.length B.expands
      simp only [List.length_append,Endpoint.instructions,List.length_map] at eq
      omega
    have pair := fullReceipt.adjacent ha
    rw [old.atStep_length] at pair
    obtain ⟨q,t,_,_,stage,ins,_,_,_⟩ := pair
    let K := J.atStep (X.path.length+skip)
    let before : K.Earlier J := J.atStep_earlier _
    have length : K.path.length = X.path.length+skip := J.atStep_path_length (by omega)
    have receipt := fullReceipt.prefix old before ins length
    have selK : skip = 1 → K.instructions[0]? = some .select := by
      intro eq
      rw [← before.instructions_eq,List.getElem?_take_of_lt (by omega : 0 < K.path.length)]
      exact selected eq
    have qPrimitive : ∃ (g' : Retention X.first K.first) (u' : ℕ → ℕ),
        g'.Primitive u' ∧ q.sameInsertion g' := by
      rw [old.first_eq_RestrictionAncestorFields,before.first_eq_RestrictionAncestorFields]
      exact ⟨g,u,prim,primitiveIns.1.trans ins.1.symm,primitiveIns.2.1.trans ins.2.1.symm,
        primitiveIns.2.2.1,primitiveIns.2.2.2.trans ins.2.2.2.symm⟩
    obtain ⟨g',u',prim',ins'⟩ := qPrimitive
    have qchron := receipt.chronological_of_primitive stage ins.2.2.1 bound selK prim' ins'
    have start : q.LiteralStart t := Or.inr ⟨qchron,qchron.1.formulas,qchron.1.leading,g',u',prim',ins'⟩
    obtain ⟨cs,expands,struct',active',keep⟩ := replay B p q skip plain structural active
      ppass fullReceipt bound selected before length ins
    let V : Segment X K J :=
      { retention := q
        clock := t
        initial := start.starts
        earlier := before
        sameFlag := before.current.choose.symm
        sameFree := (Endpoint.inputAt_free before).choose
        changes := cs
        expands := expands }
    have activeV : 0 < V.shape.length := active'
    have validV : ∀ j c, V.changes[j]? = some c → V.validChange j c :=
      fun j c hc => V.validChange_of_structural j c (struct' c (List.mem_of_getElem? hc))
    have trace := Segment.replayed_addedTrace V S B.sameFree ppass ins struct' keep
    have base := Retention.initial_matchesAlongFree prim primitiveIns bound selected
    have oldEq : X = Y.atStep X.path.length := old.atStep_length.symm
    have newEq : K = J.atStep (X.path.length+skip) := by
      rw [← length]
      exact before.atStep_length.symm
    have along := fullReceipt.maps_along_endpoints fullLength ppass (fullReceipt.count_at bound selected) base ha.le oldEq newEq old before q ins
    have map : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
        V.input (S.atStart (W.point a)) = B.input (S.input (W.point a)) := by
      intro W
      filter_upwards [along.on_earlier S.earlier W] with a cmp
      have free : p.FreeAdmitted (S.atStart (W.point a)) :=
        ((Y.field.core.real_domain_product _).mp (hs.inside (W.admissible a))).2
      have same := (cmp free).self_of_nhds
      rw [plain.input]
      exact same
    have time := Segment.replay_clock_eventually B V S plain stage stageY
    have slots (j : Fin (X.d+1)) : (V.retention.slot j).val =
        (S.retention.slot (B.outputSlot j hb.slots)).val := by
      change (q.slot j).val = (p.slot (B.outputSlot j hb.slots)).val
      rw [q.slot_eq_cast qchron.count, p.slot_eq_cast countY]
      simp only [Fin.val_cast, Segment.outputSlot, plain.1]
      rfl
    exact Segment.exact_prepend_cofinal B V S hb hs plain activeV validV valid trace map time ins
      slots start dim dim' i zero through

/-- The restriction assertion needs only the grouping of the matched
structural changes. The final room and clock may be made exact by
selection and restriction of the completed lower history. -/
theorem restriction_of_changes (origin : RootCertificate P A)
    (replay : RestrictionChangesReplay origin.prepared) : Restriction origin := by
  intro given X i r mode high run restrict low
  obtain ⟨rfl, axisReached⟩ := restrict
  change ExactOutput X i
  obtain ⟨Tag,m,k,n,d,F,b,slots,anchors,H,z,direction,zeros⟩ := axisReached
  let Y := H.endpoint
  obtain ⟨B,bp,bh,bv,active,structuralB⟩ := axis_segment direction
  obtain ⟨_,dim,norm,last,_⟩ := direction
  obtain ⟨Tag',m',k',n',d',F',b',slots',anchors',H',D,dp,dh,structuralD,smaller⟩ :=
    sectionDescent given.1 Y z r i.val high norm last zeros
  let Z := H'.endpoint
  let C := B.extend D
  have cp : C.Plain := bp
  have ch : C.Hits := bh.extend dh dp
  have struct : ∀ c ∈ C.changes, c.Structural := by
    intro c hc
    rcases List.mem_append.mp hc with own | rest
    · exact structuralB c own
    · obtain ⟨c',mem,rfl⟩ := List.mem_map.mp rest
      exact (structuralD c' mem).cast _ _
  have act : 0 < C.shape.length := by
    change 0 < ((B.changes ++ D.changes.map
      (Change.cast B.sameFlag.symm B.sameFree.symm)).filterMap Change.shape).length
    rw [List.filterMap_append,List.length_append]
    exact Nat.add_pos_left active _
  have less : Z.n < X.n := smaller.trans_eq dim
  let j := C.outputSlot i ch.slots
  have vanish (a : ℕ) : Z.samples j a = 0 := by
    change (Z.slots j).value (Z.anchors.point a) = 0
    rw [ch.values i _ (Z.anchors.admissible a),ch.exact_hit]
    exact run.1 (C.index a)
  have lowerOutput := (low Z.n less Z rfl j).1 vanish
  obtain ⟨Tag₁,m₁,k₁,n₁,d₁,F₁,b₁,Y₁,A₁,H₁,
    Tag₂,m₂,k₂,n₂,d₂,F₂,b₂,Y₂,A₂,H₂,S,sh,sv,dim',zero,through,literal⟩ := lowerOutput
  exact exact_restriction_of_changes replay C S cp ch struct act sh literal sv less.le dim' i zero through

#print axioms exact_restriction_of_changes
#print axioms restriction_of_changes

end Hilbert16.CleanRoom.InductionCases
