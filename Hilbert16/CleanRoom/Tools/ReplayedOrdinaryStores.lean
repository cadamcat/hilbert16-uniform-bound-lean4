import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestedOrdinaryFormulas
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The ordinary readings stored at the front of a replayed block

A replayed store of an ordinary input stores the retained input of the
new chart, shifted by the passive block. When a block begins with a
selection and stores of the old ordinary inputs, every chart which
replays it stores the retained ordinary inputs of its start before any
input is changed. These stored slots, together with the passive added
inputs, read all ordinary inputs of the start at every point of the
completed chart.
Source: `05-elimination.tex:48–58,247–248,254–269,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A store of the ordinary input with the given number. -/
def Instruction.StoresInput (a : ℕ) : Instruction → Prop
  | @Instruction.absorb count n' m' k' f =>
      ∃ c : Fin n', c.val = a ∧ f = (PacketFormula.ordinary c : PacketFormula count n' m' k')
  | _ => False

/-- A replayed operation which keeps the inputs keeps them. -/
theorem Retention.step_keepsInputs {E D : Endpoint source} {p : Retention E D} {i j : Instruction}
    (step : p.step i j) (keep : i.keepsInputs) : j.keepsInputs := by
  rcases step with ⟨f,rfl,rfl⟩ | ⟨c,L,c',L',rfl,rfl,_⟩ | ⟨q,r,rfl,rfl⟩ | ⟨l,l',a,_,rfl,rfl,_⟩ |
    ⟨l,l',q,c,c',r,idx,a,a',rfl,rfl,_⟩ | ⟨U,W,U',W',rfl,rfl,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    first | trivial | exact keep.elim

/-- A replayed store of an ordinary input stores the retained input,
shifted by the passive block. -/
theorem Retention.step_storesInput {E D : Endpoint source} {p : Retention E D} (hp : p.Passive)
    {i j : Instruction} (step : p.step i j) {a : ℕ} (stores : i.StoresInput a) :
    j.StoresInput ((D.n - E.n) + a) := by
  rcases step with ⟨f,rfl,rfl⟩ | ⟨c,L,c',L',rfl,rfl,_⟩ | ⟨q,r,rfl,rfl⟩ | ⟨l,l',a,_,rfl,rfl,_⟩ |
    ⟨l,l',q,c,c',r,idx,a,a',rfl,rfl,_⟩ | ⟨U,W,U',W',rfl,rfl,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨c,rfl,rfl⟩ := stores
    exact ⟨p.ordinary c,hp.1 c,rfl⟩
  all_goals exact stores.elim

/-- Before the first product restriction, a replayed continuation pairs
each operation which keeps the inputs with one which keeps them, and each
store of an ordinary input with the store of the shifted input, at the
same position. -/
theorem Retention.Trace.front_steps {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {is js : List Instruction} (h : p.Trace r is js) (hp : p.Passive) (t : ℕ)
    (noRestrict : ∀ s ≤ t, ∀ l, is[s]? ≠ some (.restrict l)) :
    (∀ i, is[t]? = some i → i.keepsInputs → ∃ j, js[t]? = some j ∧ j.keepsInputs) ∧
    (∀ a i, is[t]? = some i → i.StoresInput a →
      ∃ j, js[t]? = some j ∧ j.StoresInput ((D.n - E.n) + a)) := by
  induction h generalizing t with
  | nil =>
    exact ⟨fun _ hi => by simp at hi,fun _ _ hi => by simp at hi⟩
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record rest ih =>
    cases t with
    | zero =>
      refine ⟨fun i' hi keep => ?_,fun a i' hi stores => ?_⟩
      · obtain rfl : i = i' := Option.some.inj hi
        exact ⟨j,rfl,Retention.step_keepsInputs record.1 keep⟩
      · obtain rfl : i = i' := Option.some.inj hi
        exact ⟨j,rfl,Retention.step_storesInput hp record.1 stores⟩
    | succ s =>
      have shift : D₁.n - E₁.n = D.n - E.n := record.2.2.1.2.2.2.symm
      obtain ⟨keep,stores⟩ := ih record.2.2.2.1 s (fun s' hs' l => by
        have := noRestrict (s'+1) (by omega) l
        simpa using this)
      refine ⟨fun i' hi k' => ?_,fun a i' hi st => ?_⟩
      · simpa using keep i' (by simpa using hi) k'
      · rw [← shift]
        simpa using stores a i' (by simpa using hi) st
  | @selected E D D₁ E' D' p q r l is js actual passive same passive' slots maps rest ih =>
    exact absurd rfl (noRestrict 0 (Nat.zero_le _) l)

/-- A store of an ordinary input is a store. -/
theorem Instruction.StoresInput.absorb {i : Instruction} {a : ℕ} (h : i.StoresInput a) :
    ∃ (count n' m' k' : ℕ) (f : PacketFormula count n' m' k'), i = .absorb f := by
  cases i with
  | absorb f => exact ⟨_,_,_,_,f,rfl⟩
  | _ => exact h.elim

/-- The store of an ordinary input of a chart puts that input into the new slot. -/
theorem Endpoint.absorb_ordinary_stored (U : Endpoint source) (c : Fin U.n)
    (adm : Stage.wellFormed U.slots U.anchors (.ordinary c : U.Expression))
    (ok : (U.history.packet (.ordinary c : U.Expression)).isSome)
    (pos : ((U.history.packet (.ordinary c : U.Expression)).get ok).Positive)
    (can : Stage.canStore U.slots U.anchors (.ordinary c : U.Expression) ok) :
    ∃ s : Fin ((U.history.absorb (.ordinary c) adm ok pos can).endpoint.d+1),
      ∀ y ∈ (U.history.absorb (.ordinary c) adm ok pos can).endpoint.field.core.realDomain,
        ((U.history.absorb (.ordinary c) adm ok pos can).endpoint.slots s).value y =
          U.inputAt _ (ActualStep.absorb U (.ordinary c) adm ok pos can).earlier y (Fin.castAdd U.k c) := by
  have step := ActualStep.absorb U (.ordinary c) adm ok pos can
  have atStep : (U.history.absorb (.ordinary c) adm ok pos can).endpoint.instructions[U.instructions.length]? =
      some (.absorb (.ordinary c : U.Expression)) := by
    rw [step.instructions]
    simp
  have count : (U.history.absorb (.ordinary c) adm ok pos can).endpoint.d = U.d+1 := step.names_absorb rfl
  refine ⟨⟨U.d+1,by omega⟩,fun y hy => ?_⟩
  exact Endpoint.Earlier.stored step.earlier (.ordinary c) atStep _ rfl y hy

/-- An actual store of an ordinary input puts that input into the new slot. -/
theorem ActualStep.stored_input {D V : Endpoint source} {i : Instruction} (h : ActualStep D V i)
    {a : ℕ} (stores : i.StoresInput a) :
    ∃ (ha : a < D.n) (s : Fin (V.d+1)), ∀ y ∈ V.field.core.realDomain,
      (V.slots s).value y = D.inputAt V h.earlier y (Fin.castAdd D.k ⟨a,ha⟩) := by
  cases h with
  | absorb U f adm ok pos can =>
    obtain ⟨c,rfl,rfl⟩ := stores
    exact ⟨c.isLt,Endpoint.absorb_ordinary_stored _ c adm ok pos can⟩
  | move U M ok points =>
    obtain ⟨_,_,_,_,f,eq⟩ := stores.absorb
    exact (Move.instruction_ne_store M f eq).elim
  | solve => exact stores.elim
  | adjust => exact stores.elim
  | narrow => exact stores.elim
  | select => exact stores.elim

/-- Operations which keep the inputs, from a chart to a later stage. -/
theorem Endpoint.Earlier.sameInputs_front {J K : Endpoint source} (h : J.Earlier K) (t : ℕ)
    (front : ∀ s < t, ∀ i, K.instructions[J.path.length + s]? = some i → i.keepsInputs)
    (inside : J.path.length + t ≤ K.path.length) :
    J.SameInputs (K.atStep (J.path.length + t)) := by
  induction t with
  | zero =>
    rw [Nat.add_zero,h.atStep_length]
    exact Endpoint.SameInputs.refl J
  | succ s ih =>
    have prior := ih (fun s' hs' => front s' (by omega)) (by omega)
    have lt : J.path.length + s < K.instructions.length := by
      simp only [Endpoint.instructions,List.length_map]
      omega
    obtain ⟨i,hi⟩ : ∃ i, K.instructions[J.path.length + s]? = some i :=
      ⟨_,List.getElem?_eq_getElem lt⟩
    have next := K.each_unchanged (J.path.length + s) i hi (front s (by omega) i hi)
    rw [show J.path.length + (s+1) = J.path.length + s + 1 by omega]
    exact prior.trans next

/-- A store of an ordinary input after operations which keep the inputs
reads that input of the earlier chart at every point of a later chart. -/
theorem Endpoint.Earlier.stores_input_at {J K : Endpoint source} (h : J.Earlier K) {t a : ℕ}
    (front : ∀ s < t, ∀ i, K.instructions[J.path.length + s]? = some i → i.keepsInputs)
    (store : ∃ i, K.instructions[J.path.length + t]? = some i ∧ i.StoresInput a) (ha : a < J.n) :
    ∃ s : Fin (K.d+1), ∀ x ∈ K.field.core.realDomain,
      (K.slots s).value x = J.inputAt K h x (Fin.castAdd J.k ⟨a,ha⟩) := by
  obtain ⟨i,hi,stores⟩ := store
  have lt : J.path.length + t < K.path.length := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simpa [Endpoint.instructions] using this
  let D := K.atStep (J.path.length + t)
  let V := K.atStep (J.path.length + t + 1)
  have act : ActualStep D V i := K.each_actual (J.path.length + t) i hi
  obtain ⟨ha',s,value⟩ := act.stored_input stores
  obtain ⟨hJD,dim,read⟩ := h.sameInputs_front t front lt.le
  have hVK : V.Earlier K := K.atStep_earlier _
  have hDK : D.Earlier K := K.atStep_earlier _
  refine ⟨Fin.castLE (Nat.succ_le_succ hVK.d_le) s,fun x hx => ?_⟩
  rw [hVK.slot s _ rfl x hx,value _ (hVK.inside x hx)]
  have chainD : D.inputAt V act.earlier (V.inputAt K hVK x) = D.inputAt K hDK x := by
    rw [← Function.comp_apply (f := D.inputAt V act.earlier),← Endpoint.inputAt_trans]
  have chainJ : J.inputAt K h x = J.inputAt D hJD (D.inputAt K hDK x) := by
    rw [← Function.comp_apply (f := J.inputAt D hJD),← Endpoint.inputAt_trans]
  rw [chainD,chainJ,read]
  exact congrArg _ (Fin.ext rfl)

/-- The slots which store the retained ordinary inputs and the passive
added inputs read every ordinary input of the start at every point. -/
theorem Segment.ordinary_formulas_of_slots {X J U : Endpoint source} (Q : Segment X J U)
    (stored : ∀ i : Fin X.n, ∃ s : Fin (U.d+1), ∀ x ∈ U.field.core.realDomain,
      (U.slots s).value x = Q.atStart x (Fin.castAdd J.k (Q.retention.ordinary i)))
    (pass : Q.retention.Passive) (dim : J.n = U.n)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ Q.shape, sh.keeps (.ordinary a) (.ordinary a)) :
    ∃ ord : Fin J.n → U.Expression,
      (∀ j, (∃ i : Fin (U.d+1), ord j = .base i) ∨ (∃ i : Fin U.n, ord j = .ordinary i)) ∧
      ∀ j x, x ∈ U.field.core.realDomain → U.history.value (ord j) x = Q.atStart x (Fin.castAdd J.k j) := by
  classical
  have each (j : Fin J.n) : ∃ f : U.Expression,
      ((∃ i : Fin (U.d+1), f = .base i) ∨ (∃ i : Fin U.n, f = .ordinary i)) ∧
      ∀ x ∈ U.field.core.realDomain, U.history.value f x = Q.atStart x (Fin.castAdd J.k j) := by
    by_cases old : j ∈ range Q.retention.ordinary
    · obtain ⟨i,rfl⟩ := old
      obtain ⟨s,read⟩ := stored i
      exact ⟨.base s,Or.inl ⟨s,rfl⟩,fun x hx => read x hx⟩
    · let i := Fin.cast dim j
      have early := (pass.ordinary_not_range j).mp old
      have trace : Change.preserves Q.changes (InputPlace.ofIndex (Fin.castAdd J.k j))
          (InputPlace.ofIndex (Fin.castAdd U.k i)) := by
        rw [InputPlace.ofIndex_left,InputPlace.ofIndex_left]
        change Change.preserves Q.changes (.ordinary j.val) (.ordinary j.val)
        exact Change.preserves_of_each _ _ (keep _ early)
      exact ⟨.ordinary i,Or.inr ⟨i,rfl⟩,fun x _ => (Q.read_retained trace x).symm⟩
  choose ord form values using each
  exact ⟨ord,form,values⟩

/-- When the completed chart first keeps its inputs and stores each
retained ordinary input of the start, the stored slots and the passive
added inputs read every ordinary input of the start. -/
theorem Segment.ordinary_formulas_of_front_stores {X J U : Endpoint source} (Q : Segment X J U)
    (pass : Q.retention.Passive) (dim : J.n = U.n)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ Q.shape, sh.keeps (.ordinary a) (.ordinary a))
    (stores : ∀ i : Fin X.n, ∃ t,
      (∀ s < t, ∀ ins, U.instructions[J.path.length + s]? = some ins → ins.keepsInputs) ∧
      ∃ ins, U.instructions[J.path.length + t]? = some ins ∧ ins.StoresInput ((J.n - X.n) + i.val)) :
    ∃ ord : Fin J.n → U.Expression,
      (∀ j, (∃ i : Fin (U.d+1), ord j = .base i) ∨ (∃ i : Fin U.n, ord j = .ordinary i)) ∧
      ∀ j x, x ∈ U.field.core.realDomain → U.history.value (ord j) x = Q.atStart x (Fin.castAdd J.k j) := by
  apply Q.ordinary_formulas_of_slots _ pass dim keep
  intro i
  obtain ⟨t,front,store⟩ := stores i
  have ha : (J.n - X.n) + i.val < J.n := by
    have := (Q.retention.ordinary i).isLt
    rw [pass.1 i] at this
    exact this
  obtain ⟨s,read⟩ := Q.earlier.stores_input_at front store ha
  refine ⟨s,fun x hx => ?_⟩
  rw [read x hx]
  change J.inputAt U Q.earlier x _ = J.inputAt U Q.earlier x _
  congr 1
  exact Fin.ext (by simp [pass.1 i])

#print axioms Retention.step_keepsInputs
#print axioms Retention.step_storesInput
#print axioms Retention.Trace.front_steps
#print axioms Instruction.StoresInput.absorb
#print axioms Endpoint.absorb_ordinary_stored
#print axioms ActualStep.stored_input
#print axioms Endpoint.Earlier.sameInputs_front
#print axioms Endpoint.Earlier.stores_input_at
#print axioms Segment.ordinary_formulas_of_slots
#print axioms Segment.ordinary_formulas_of_front_stores

end Hilbert16.CleanRoom
