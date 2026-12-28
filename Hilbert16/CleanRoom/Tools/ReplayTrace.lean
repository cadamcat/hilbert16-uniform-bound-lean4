import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Transport
/-! # A replayed continuation, operation by operation

Each replayed operation appends one operation to the replaying chart,
paired with the original one by the running comparison. The old scalar
names keep their positions and every new name is the next new name of
the replaying chart. Recording the running comparisons in order lets a
later step read what an earlier store made of a name.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- An actual operation appends itself to the instruction list. -/
theorem ActualStep.instructions {U V : Endpoint source} {i : Instruction} (h : ActualStep U V i) :
    V.instructions = U.instructions ++ [i] := by
  cases h with
  | absorb U f adm ok pos can => exact U.history.absorb_instructions f adm ok pos can
  | move U M ok points => exact U.history.move_instructions M ok points
  | solve H idx reg ok s strict along => exact H.implicit_instructions idx reg ok s strict along
  | adjust U offset small fixed ok => exact U.history.adjust_instructions offset small fixed ok
  | narrow _ O S cut points =>
    have path : (U.narrowTo O S cut points).path = Position.append U U.path (.narrow O S) id id := by
      cases U
      rfl
    rw [Endpoint.instructions,path]
    exact Position.append_instructions (E := U) (.narrow O S) id id
  | select U s grows => exact U.history.subsequence_instructions s grows

/-- An actual operation keeps the flag and the free inputs. -/
theorem ActualStep.counts {U V : Endpoint source} {i : Instruction} (h : ActualStep U V i) :
    V.m = U.m ∧ V.k = U.k := by
  cases h <;> exact ⟨rfl,rfl⟩

/-- A move never stores a formula. -/
theorem Move.instruction_ne_store {N L d N' M K : ℕ} {a : Space N} {c : Space L}
    (move : Move a c) (f : PacketFormula d N' M K) : move.instruction ≠ .absorb f := by
  cases move <;> intro eq <;> cases eq

/-- A store appends one scalar name. -/
theorem ActualStep.names_absorb {U V : Endpoint source} {i : Instruction} (h : ActualStep U V i)
    {d N M K : ℕ} {f : PacketFormula d N M K} (hi : i = .absorb f) : V.d = U.d+1 := by
  cases h with
  | absorb => rfl
  | move U M _ _ => exact False.elim (M.instruction_ne_store f hi)
  | solve => cases hi
  | adjust => cases hi
  | narrow => cases hi
  | select => cases hi

/-- Every other operation keeps the scalar names. -/
theorem ActualStep.names_other {U V : Endpoint source} {i : Instruction} (h : ActualStep U V i)
    (other : ∀ (d N M K : ℕ) (f : PacketFormula d N M K), i ≠ .absorb f) : V.d = U.d := by
  cases h with
  | absorb U f adm ok pos can => exact (other _ _ _ _ f rfl).elim
  | move => rfl
  | solve => rfl
  | adjust => rfl
  | narrow => rfl
  | select => rfl

/-- An actual operation continues the chart it starts from. -/
theorem ActualStep.earlier {U V : Endpoint source} {i : Instruction} (h : ActualStep U V i) :
    U.Earlier V := by
  cases h with
  | absorb U f adm ok pos can => exact (U.history.storeSegment f adm ok pos can).earlier
  | move U M ok points => exact U.history.move_earlier M ok points
  | solve H idx reg ok s strict along => exact H.implicit_earlier idx reg ok s strict along
  | adjust U offset small fixed ok => exact U.history.adjust_earlier offset small fixed ok
  | narrow _ O S cut points =>
    have path : (U.narrowTo O S cut points).path = Position.append U U.path (.narrow O S) id id := by
      cases U
      rfl
    exact (Endpoint.at_last_step path).choose
  | select U s grows => exact U.history.subsequence_earlier s grows

/-- A position of a chart one operation later is a position of the
earlier chart, or the new operation at the earlier chart. -/
theorem Endpoint.Earlier.path_mem_of_step {D V : Endpoint source} (h : D.Earlier V) {j : Instruction}
    (ins : V.instructions = D.instructions ++ [j]) {c : Position source (V.n+V.k)} (hc : c ∈ V.path) :
    (∃ c' ∈ D.path, c'.before = c.before ∧ c'.instruction = c.instruction) ∨
      (c.before = D ∧ c.instruction = j) := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hc
  have lenV : V.path.length = D.path.length + 1 := by
    have := congrArg List.length ins
    simpa [Endpoint.instructions] using this
  have kV : k < V.path.length := (List.getElem?_eq_some_iff.mp hk).choose
  have beforeV : V.atStep k = c.before := by simp [Endpoint.atStep, hk]
  have instrV : V.instructions[k]? = some c.instruction := by
    rw [Endpoint.instructions, List.getElem?_map, hk]
    rfl
  rcases Nat.lt_or_ge k D.path.length with lt | ge
  · left
    obtain ⟨c',hc'⟩ : ∃ c', D.path[k]? = some c' := ⟨_, List.getElem?_eq_getElem lt⟩
    refine ⟨c', List.mem_of_getElem? hc', ?_, ?_⟩
    · have e1 : D.atStep k = c'.before := by simp [Endpoint.atStep, hc']
      rw [← e1, ← beforeV, h.atStep_lt lt]
    · have instrD : D.instructions[k]? = some c'.instruction := by
        rw [Endpoint.instructions, List.getElem?_map, hc']
        rfl
      rw [ins, List.getElem?_append_left (by simpa [Endpoint.instructions] using lt), instrD] at instrV
      exact Option.some.inj instrV
  · right
    have eq : k = D.path.length := by omega
    subst eq
    refine ⟨beforeV.symm.trans h.atStep_length, ?_⟩
    rw [ins, List.getElem?_append_right (by simp [Endpoint.instructions])] at instrV
    simp [Endpoint.instructions] at instrV
    exact instrV.symm

/-- One replayed operation: its pairing with the original operation
under the running comparison, the actual replaying operation, the next
comparison, the positions of the old and of the new scalar names, and
the commuting input maps of the two operations. -/
def Retention.StepRecord {E D E' V : Endpoint source} (p : Retention E D) (out : Retention E' V)
    (i j : Instruction) : Prop :=
  p.step i j ∧ ActualStep D V j ∧ out.sameInsertion p ∧ out.Passive ∧
    (∀ x : Fin (E.d+1), ∃ y : Fin (E'.d+1), y.val = x.val ∧ (out.slot y).val = (p.slot x).val) ∧
    (∀ y : Fin (E'.d+1), E.d < y.val → (out.slot y).val = D.d + (y.val - E.d)) ∧
    p.AdjacentMaps out

/-- An operation which stores no name keeps all name positions. -/
theorem Retention.StepRecord.of_slots {E D E' V : Endpoint source} {p : Retention E D}
    {out : Retention E' V} {i j : Instruction} (step : p.step i j) (actual : ActualStep D V j)
    (ins : out.sameInsertion p) (pass : out.Passive) (count : E'.d = E.d)
    (slots : ∀ x : Fin (E.d+1), (out.slot (Fin.cast (by omega) x)).val = (p.slot x).val)
    (maps : p.AdjacentMaps out) :
    p.StepRecord out i j := by
  refine ⟨step,actual,ins,pass,fun x => ⟨Fin.cast (by omega) x,rfl,slots x⟩,?_,maps⟩
  intro y hy
  have := y.isLt
  omega

/-- A pair of matched moves has commuting input maps. -/
theorem Retention.moved_adjacentMaps {E D : Endpoint source} (p : Retention E D) {l l' : ℕ}
    {c : Space l} {c' : Space l'} (M : Move E.b c) (N : Move D.b c') (old : (M.calculate E.slots).isSome)
    (new : (N.calculate D.slots).isSome)
    (oldSamples : RegimeAt (M.slots E.slots old 0).core (M.sample E.k E.anchors.point))
    (newSamples : RegimeAt (N.slots D.slots new 0).core (N.sample D.k D.anchors.point))
    (ordinary : Fin l ↪ Fin l') (base : ∀ i, c' (ordinary i) = c i) (passive : p.Passive)
    (after : (p.moved M N old new oldSamples newSamples ordinary base).Passive)
    (action : p.step M.instruction N.instruction) :
    p.AdjacentMaps (p.moved M N old new oldSamples newSamples ordinary base) := by
  intro o n
  have inE : E.inputAt (E.afterMove M old oldSamples) o = M.input E.k :=
    E.history.move_inputAt M old oldSamples o
  have inD : D.inputAt (D.afterMove N new newSamples) n = N.input D.k :=
    D.history.move_inputAt N new newSamples n
  rw [inE,inD]
  exact fun _ => Filter.Eventually.of_forall fun _ _ => Filter.Eventually.of_forall fun x =>
    p.moved_map M N old new oldSamples newSamples ordinary base passive after action x

/-- A replayed continuation with its running comparisons. -/
inductive Retention.Trace : {E D E' D' : Endpoint source} → Retention E D → Retention E' D' →
    List Instruction → List Instruction → Prop
  | nil {E D : Endpoint source} (p : Retention E D) : Retention.Trace p p [] []
  | cons {E D E₁ D₁ E' D' : Endpoint source} {p : Retention E D} {q : Retention E₁ D₁}
      {r : Retention E' D'} {i j : Instruction} {is js : List Instruction}
      (actual : ActualStep E E₁ i) (passive : p.Passive) (record : p.StepRecord q i j)
      (rest : Retention.Trace q r is js) : Retention.Trace p r (i :: is) (j :: js)
  /-- The replaying chart may first select its anchors before replaying a
  zero section. -/
  | selected {E D D₁ E' D' : Endpoint source} {p : Retention E D} {q : Retention E D₁}
      {r : Retention E' D'} {l : ℕ} {is js : List Instruction}
      (actual : ActualStep D D₁ .select) (passive : p.Passive) (same : q.sameInsertion p)
      (passive' : q.Passive) (slots : ∀ x, (q.slot x).val = (p.slot x).val)
      (maps : p.AdjacentMaps q) (rest : Retention.Trace q r (.restrict l :: is) js) :
      Retention.Trace p r (.restrict l :: is) (.select :: js)

namespace Retention.Trace

variable {E D E' D' E'' D'' : Endpoint source}

theorem single {p : Retention E D} {q : Retention E' D'} {i j : Instruction}
    (actual : ActualStep E E' i) (passive : p.Passive) (record : p.StepRecord q i j) :
    Trace p q [i] [j] :=
  .cons actual passive record (.nil q)

theorem append {p : Retention E D} {q : Retention E' D'} {r : Retention E'' D''}
    {is js is' js' : List Instruction} (h : Trace p q is js) (g : Trace q r is' js') :
    Trace p r (is ++ is') (js ++ js') := by
  induction h with
  | nil => exact g
  | cons actual passive record _ ih => exact .cons actual passive record (ih g)
  | selected actual passive same passive' slots maps _ ih => exact .selected actual passive same passive' slots maps (ih g)

theorem split {p : Retention E D} {r : Retention E' D'} (is : List Instruction)
    {is' js : List Instruction} (h : Trace p r (is ++ is') js) :
    ∃ (E₁ D₁ : Endpoint source) (q : Retention E₁ D₁) (js₁ js₂ : List Instruction),
      js = js₁ ++ js₂ ∧ Trace p q is js₁ ∧ Trace q r is' js₂ := by
  generalize eq : is ++ is' = all at h
  induction h generalizing is with
  | @nil E D p =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq
    exact ⟨E,D,p,[],[],rfl,.nil p,.nil p⟩
  | @cons E D E₁ D₁ E' D' p q r i j is₀ js₀ actual passive record rest ih =>
    cases is with
    | nil =>
      subst eq
      exact ⟨E,D,p,[],j :: js₀,rfl,.nil p,.cons actual passive record rest⟩
    | cons i₀ is₁ =>
      obtain ⟨rfl,eq'⟩ := List.cons_eq_cons.mp eq
      obtain ⟨E₂,D₂,q',js₁,js₂,hjs,first,second⟩ := ih is₁ eq'
      exact ⟨E₂,D₂,q',j :: js₁,js₂,by rw [hjs]; rfl,.cons actual passive record first,second⟩
  | @selected E D D₁ E' D' p q r l is₀ js₀ actual passive same passive' slots maps rest ih =>
    cases is with
    | nil =>
      subst eq
      exact ⟨E,D,p,[],.select :: js₀,rfl,.nil p,.selected actual passive same passive' slots maps rest⟩
    | cons i₀ is₁ =>
      obtain ⟨E₂,D₂,q',js₁,js₂,hjs,first,second⟩ := ih (i₀ :: is₁) eq
      obtain ⟨rfl,_⟩ := List.cons_eq_cons.mp eq
      exact ⟨E₂,D₂,q',.select :: js₁,js₂,by rw [hjs]; rfl,.selected actual passive same passive' slots maps first,second⟩

/-- The replaying chart appends exactly the replayed operations, and the
original chart is continued by the original ones. -/
theorem instructions {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : Trace p r is js) :
    D'.instructions = D.instructions ++ js ∧ E'.instructions = E.instructions ++ is ∧
      D'.m = D.m ∧ D'.k = D.k := by
  induction h with
  | nil => exact ⟨by simp,by simp,rfl,rfl⟩
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record rest ih =>
    obtain ⟨hD,hE,hm,hk⟩ := ih
    obtain ⟨_,act,_⟩ := record
    obtain ⟨cm,ck⟩ := act.counts
    refine ⟨?_,?_,hm.trans cm,hk.trans ck⟩
    · rw [hD,act.instructions]
      simp
    · rw [hE,actual.instructions]
      simp
  | @selected E D D₁ E' D' p q r l is js actual passive same passive' slots maps rest ih =>
    obtain ⟨hD,hE,hm,hk⟩ := ih
    obtain ⟨cm,ck⟩ := actual.counts
    refine ⟨?_,hE,hm.trans cm,hk.trans ck⟩
    rw [hD,actual.instructions]
    simp

/-- Both charts are continued. -/
theorem earlier {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : Trace p r is js) : E.Earlier E' ∧ D.Earlier D' := by
  induction h with
  | nil => exact ⟨Or.inl rfl,Or.inl rfl⟩
  | cons actual _ record _ ih => exact ⟨actual.earlier.trans ih.1,record.2.1.earlier.trans ih.2⟩
  | selected actual _ _ _ _ _ _ ih => exact ⟨ih.1,actual.earlier.trans ih.2⟩

end Retention.Trace

#print axioms ActualStep.instructions
#print axioms ActualStep.earlier
#print axioms Endpoint.Earlier.path_mem_of_step
#print axioms Retention.StepRecord.of_slots
#print axioms Retention.Trace.split
#print axioms Retention.Trace.instructions
#print axioms Retention.Trace.earlier

end Hilbert16.CleanRoom
