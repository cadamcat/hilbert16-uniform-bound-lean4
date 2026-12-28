import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PaddedChain
import Hilbert16.CleanRoom.Tools.PaddedEndpoint
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.PrefixSupport
/-! # The padded list read again

The padded endpoint is a selection of the endpoint along the identity: the
inserted identity selections keep the clock. The padded list is the list with a
selection inserted before each correction, so the padded calculation is the
calculation read again with selections inserted, with the same start, retention,
inputs and hits. Before an old change other than a correction its stage is the
padded old stage. After the start every correction of the padded endpoint
follows a selection.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–58,254–262,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace StageChain

variable {Tag₀ : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P₀ : RealPacketField Tag₀ F₀ n₀ b₀} {A₀ : PacketRegimeWitness P₀.core}
  {root : RootCertificate P₀ A₀} {m' k' : ℕ} {F' : FlagSignature m' k'} {free : Fin k₀ ↪o Fin k'}
  {Tag : Type} {n' d : ℕ} {b' : Space n'} {Y : Fin (d + 1) → RealPacketField Tag F' n' b'}
  {B : PacketRegimeWitness (Y 0).core}

/-- The padded history has the clock of the history. -/
theorem padAfter_index (depth : ℕ) (H : StageChain root free Y B) : (padAfter depth H).index = H.index := by
  unfold StageChain.index
  induction H with
  | start o i => rfl
  | @absorb _ _ _ _ Y B H ready f adm ok pos can ih =>
    show (fun a => (padAfter depth H).placement.2 (a + (Stage.store_tail Y B f ok ready can).choose)) =
      (fun a => H.placement.2 (a + (Stage.store_tail Y B f ok ready can).choose))
    rw [ih]
  | move H M ok pts ih => exact ih
  | implicit H idx ready reg ok s strict along ih =>
    show (padAfter depth H).placement.2 ∘ s = H.placement.2 ∘ s
    rw [ih]
  | adjust H off small fixed ok ih =>
    by_cases hd : depth ≤ H.path.length
    · have step : padAfter depth (StageChain.adjust H off small fixed ok) =
          StageChain.adjust (StageChain.subsequence (padAfter depth H) id strictMono_id) off small fixed ok :=
        if_pos hd
      rw [step]
      show (padAfter depth H).placement.2 ∘ id = H.placement.2
      rw [ih]
      rfl
    · have step : padAfter depth (StageChain.adjust H off small fixed ok) =
          StageChain.adjust (padAfter depth H) off small fixed ok := if_neg hd
      rw [step]
      exact ih
  | narrow H U W hc pts ih => exact ih
  | subsequence H s hs ih =>
    show (padAfter depth H).placement.2 ∘ s = H.placement.2 ∘ s
    rw [ih]

end StageChain

/-- The padded endpoint is a selection of the endpoint along the identity. -/
theorem Endpoint.padAfter_selectedFields (depth : ℕ) (E : Endpoint source) :
    E.SelectedFields (E.padAfter depth) id :=
  ⟨E.anchors, ⟨E.history.oldFree, E.history.chain.padAfter depth⟩, rfl, rfl, rfl,
    StageChain.padAfter_index depth E.history.chain⟩

theorem Change.map_cast_rfl {m k : ℕ} (h₁ : m = m) (h₂ : k = k) (cs : List (Change m k)) :
    cs.map (Change.cast h₁ h₂) = cs := by
  have eq : Change.cast h₁ h₂ = id := funext fun _ => rfl
  rw [eq, List.map_id]

theorem Change.cast_rfl_self {m k : ℕ} (h₁ : m = m) (h₂ : k = k) (c : Change m k) :
    Change.cast h₁ h₂ c = c := rfl

/-- The padded list extends the list quietly. -/
theorem padChanges_quietly {m k : ℕ} : ∀ cs : List (Change m k), Change.QuietlyExtends (padChanges cs) cs
  | [] => .nil
  | c :: cs => by
    unfold padChanges
    rw [List.flatMap_cons]
    cases h : c.isAdjust
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
      exact .keep c (padChanges_quietly cs)
    · simp only [h, ↓reduceIte, List.cons_append, List.nil_append]
      exact .quiet .select trivial (.keep c (padChanges_quietly cs))

theorem flatMap_take_prefix {α β : Type*} (l : List α) (f : α → List β) (j : ℕ) :
    (l.flatMap f).take ((l.take j).flatMap f).length = (l.take j).flatMap f := by
  have e : l.flatMap f = (l.take j).flatMap f ++ (l.drop j).flatMap f := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [e, List.take_left]

theorem padInstructions_drop (depth : ℕ) (l : List Instruction) (h : depth ≤ l.length) :
    (padInstructions depth l).drop depth = (l.drop depth).flatMap (fun i => if i.isAdjust then [.select, i] else [i]) := by
  unfold padInstructions
  rw [List.drop_left' (List.length_take_of_le h)]

/-- In a padded list every correction follows a selection. -/
theorem selectsBeforeCorrections_pad :
    ∀ l : List Instruction,
      Instruction.SelectsBeforeCorrections (l.flatMap (fun i => if i.isAdjust then [.select, i] else [i]))
  | [] => fun j h => by simp at h
  | a :: l => by
    intro j hj
    rw [List.flatMap_cons] at hj ⊢
    cases ha : a.isAdjust
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.singleton_append] at hj ⊢
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        simp [Instruction.isAdjust] at ha
      | succ j =>
        rw [List.getElem?_cons_succ] at hj
        obtain ⟨j', e, hj'⟩ := selectsBeforeCorrections_pad l j hj
        exact ⟨j' + 1, by omega, by rwa [List.getElem?_cons_succ]⟩
    · simp only [ha, ↓reduceIte, List.cons_append, List.nil_append] at hj ⊢
      cases j with
      | zero => simp at hj
      | succ j =>
        cases j with
        | zero => exact ⟨0, rfl, rfl⟩
        | succ j =>
          rw [List.getElem?_cons_succ, List.getElem?_cons_succ] at hj
          obtain ⟨j', e, hj'⟩ := selectsBeforeCorrections_pad l j hj
          exact ⟨j' + 2, by omega, by rw [List.getElem?_cons_succ, List.getElem?_cons_succ]; exact hj'⟩

namespace Segment

variable {X I E : Endpoint source}

/-- The padded calculation is the calculation read again with selections
inserted. -/
theorem padded_quietCopy (C : Segment X I E) : C.QuietCopy C.padded id id where
  physical := Endpoint.selectedFields_self X
  final := Endpoint.padAfter_selectedFields I.path.length E
  strict := strictMono_id
  hn := rfl
  hk := rfl
  hm := rfl
  hd := rfl
  flag := HEq.rfl
  index := funext fun a => congrFun C.padded_index a
  input := heq_of_eq C.padded_input
  map := heq_of_eq C.padded_atStart
  changes := by
    rw [Change.map_cast_rfl]
    exact padChanges_quietly C.changes
  position := HEq.rfl
  node := HEq.rfl
  free := HEq.rfl
  slot := HEq.rfl

/-- Before an old change other than a correction, the padded list has the old
change, after the padded old prefix, at the padded old stage. -/
theorem padded_place (C : Segment X I E) {j : ℕ} {c : Change I.m I.k} (hc : C.changes[j]? = some c)
    (na : c.isAdjust = false) :
    C.padded.changes[(padChanges (C.changes.take j)).length]? = some c ∧
      C.padded.changes.take (padChanges (C.changes.take j)).length = padChanges (C.changes.take j) ∧
      C.padded.stage (padChanges (C.changes.take j)).length = (C.stage j).padAfter I.path.length := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hc
  have decomp : C.changes = C.changes.take j ++ c :: C.changes.drop (j + 1) := by
    have e := List.take_append_drop j C.changes
    rw [List.drop_eq_getElem_cons hlt, hget] at e
    exact e.symm
  have split : padChanges C.changes =
      padChanges (C.changes.take j) ++ c :: padChanges (C.changes.drop (j + 1)) := by
    calc padChanges C.changes = padChanges (C.changes.take j ++ c :: C.changes.drop (j + 1)) :=
          congrArg padChanges decomp
      _ = _ := by
          unfold padChanges
          simp [List.flatMap_append, na]
  have take : C.padded.changes.take (padChanges (C.changes.take j)).length = padChanges (C.changes.take j) := by
    change (padChanges C.changes).take _ = _
    rw [split, List.take_left]
  refine ⟨?_, take, ?_⟩
  · change (padChanges C.changes)[(padChanges (C.changes.take j)).length]? = some c
    rw [split, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  · have lenPad : ((C.stage j).padAfter I.path.length).path.length =
        C.padded.boundary (padChanges (C.changes.take j)).length := by
      rw [Endpoint.padAfter_path_length, ← C.stage_instructions j,
        padInstructions_append I.path.length I.instructions ((C.changes.take j).flatMap Change.instructions)
          (by rw [Endpoint.instructions, List.length_map]),
        ← padChanges_instructions]
      unfold Segment.boundary
      rw [take]
      simp only [List.length_append]
    change (E.padAfter I.path.length).atStep (C.padded.boundary _) = _
    rw [← lenPad]
    exact Endpoint.padAfter_atStep I.path.length E (C.boundary_le j)

/-- The stages of the padded calculation at the places of the old shaped
changes are the padded old stages. -/
theorem padded_stages (C : Segment X I E) :
    ∀ j c, C.changes[j]? = some c → c.shape.isSome →
      ∃ j' u, C.padded.changes[j']? = some (Change.cast (rfl : I.m = I.m).symm (rfl : I.k = I.k).symm c) ∧
        Change.QuietlyExtends (C.padded.changes.take j')
          ((C.changes.map (Change.cast (rfl : I.m = I.m).symm (rfl : I.k = I.k).symm)).take j) ∧
        StrictMono u ∧ (C.stage j).SelectedFields (C.padded.stage j') u := by
  intro j c hc sh
  have na : c.isAdjust = false := by
    cases c <;> simp_all [Change.shape, Change.isAdjust]
  obtain ⟨h1, h2, h3⟩ := C.padded_place hc na
  refine ⟨(padChanges (C.changes.take j)).length, id, by rw [Change.cast_rfl_self]; exact h1, ?_, strictMono_id, ?_⟩
  · rw [h2, Change.map_cast_rfl]
    exact padChanges_quietly _
  · rw [h3]
    exact Endpoint.padAfter_selectedFields _ _

/-- After the start every correction of the padded endpoint follows a
selection. -/
theorem padded_selectsBeforeCorrections (C : Segment X I E) :
    Instruction.SelectsBeforeCorrections ((E.padAfter I.path.length).instructions.drop I.path.length) := by
  have le : I.path.length ≤ E.instructions.length := by
    rw [← C.expands, List.length_append, Endpoint.instructions, List.length_map]
    omega
  rw [Endpoint.padAfter_instructions, padInstructions_drop _ _ le]
  exact selectsBeforeCorrections_pad _

end Segment

#print axioms StageChain.padAfter_index
#print axioms Segment.padded_quietCopy
#print axioms Segment.padded_place
#print axioms Segment.padded_stages
#print axioms Segment.padded_selectsBeforeCorrections

end Hilbert16.CleanRoom
