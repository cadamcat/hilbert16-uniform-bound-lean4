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
import Hilbert16.CleanRoom.AnchorFree
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PaddedChain
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.PrefixSupport
/-! # The padded endpoint and the padded list

The endpoint with its history padded after a depth has the same fields and
regime. Every position of the history has a position of the padded history at
the padded earlier stage, with the same input and clock. So a stage with at most
that many operations is an earlier stage of the padded endpoint with the same
input and clock, and the stage of the padded endpoint after the padded number of
operations is the padded stage. A list on an active chart padded after its
start, with a selection before each correction, is a list on the padded
endpoint with the same retention, clock and start.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–58,254–262,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The endpoint with its history padded after `depth` operations. -/
def Endpoint.padAfter (depth : ℕ) (E : Endpoint source) : Endpoint source :=
  ⟨E.Tag, E.m, E.k, E.n, E.d, E.F, E.b, E.slots, E.anchors,
    ⟨E.history.oldFree, E.history.chain.padAfter depth⟩⟩

namespace Position

/-- Each position of the second list has a position of the first at the
padded earlier stage, with the same input and clock. -/
def PaddedFrom (depth : ℕ) {N : ℕ} (ps' ps : List (Position source N)) : Prop :=
  ∀ q ∈ ps, ∃ q' ∈ ps', q'.before = q.before.padAfter depth ∧ HEq q'.input q.input ∧ q'.index = q.index

theorem mem_append {N : ℕ} {E : Endpoint source} {ps : List (Position source (E.n + E.k))}
    {i : Instruction} {f : Space N → Space (E.n + E.k)} {s : ℕ → ℕ} {q : Position source N} :
    q ∈ Position.append E ps i f s ↔
      (∃ p ∈ ps, (⟨p.before, p.instruction, p.input ∘ f, p.index ∘ s⟩ : Position source N) = q) ∨
        q = ⟨E, i, f, s⟩ := by
  simp only [Position.append, List.mem_append, List.mem_map, List.mem_singleton]

theorem heq_comp_right {α β β' γ : Type} {g : α → β} {g' : α → β'} (f : γ → α) (e : β' = β)
    (h : HEq g' g) : HEq (g' ∘ f) (g ∘ f) := by
  subst e
  obtain rfl := eq_of_heq h
  rfl

theorem space_eq_of_padAfter {depth : ℕ} {D D' : Endpoint source} (hb : D' = D.padAfter depth) :
    Space (D'.n + D'.k) = Space (D.n + D.k) := by
  subst hb
  rfl

theorem PaddedFrom.append {depth : ℕ} {E : Endpoint source}
    (rel : PaddedFrom depth (E.padAfter depth).path E.path) {N : ℕ} (i : Instruction)
    (f : Space N → Space (E.n + E.k)) (s : ℕ → ℕ) :
    PaddedFrom depth (Position.append (E.padAfter depth) (E.padAfter depth).path i f s)
      (Position.append E E.path i f s) := by
  intro q hq
  rcases mem_append.mp hq with ⟨p, hp, rfl⟩ | rfl
  · obtain ⟨p', hp', hb, hi, hs⟩ := rel p hp
    exact ⟨_, mem_append.mpr (Or.inl ⟨p', hp', rfl⟩), hb,
      heq_comp_right f (space_eq_of_padAfter hb) hi,
      by simp only [hs]⟩
  · exact ⟨_, mem_append.mpr (Or.inr rfl), rfl, HEq.rfl, rfl⟩

end Position

namespace StageChain

variable {Tag₀ : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P₀ : RealPacketField Tag₀ F₀ n₀ b₀} {A₀ : PacketRegimeWitness P₀.core}
  {root : RootCertificate P₀ A₀} {m' k' : ℕ} {F' : FlagSignature m' k'} {free : Fin k₀ ↪o Fin k'}
  {Tag : Type} {n' d : ℕ} {b' : Space n'} {Y : Fin (d + 1) → RealPacketField Tag F' n' b'}
  {B : PacketRegimeWitness (Y 0).core}

/-- Every position of a history has a position of the padded history at the
padded earlier stage, with the same input and clock. -/
theorem padAfter_paddedFrom (depth : ℕ) (H : StageChain root free Y B) :
    Position.PaddedFrom depth (padAfter depth H).path H.path := by
  induction H with
  | start o i => intro q hq; exact (List.not_mem_nil hq).elim
  | absorb H ready f adm ok pos can ih => exact Position.PaddedFrom.append (E := H.endpoint) ih _ _ _
  | move H M ok pts ih => exact Position.PaddedFrom.append (E := H.endpoint) ih _ _ _
  | implicit H idx ready reg ok s strict along ih =>
    exact Position.PaddedFrom.append (E := H.endpoint) ih _ _ _
  | adjust H off small fixed ok ih =>
    by_cases hd : depth ≤ H.path.length
    · have step : padAfter depth (StageChain.adjust H off small fixed ok) =
          StageChain.adjust (StageChain.subsequence (padAfter depth H) id strictMono_id) off small fixed ok :=
        if_pos hd
      rw [step]
      intro q hq
      rcases Position.mem_append.mp hq with ⟨p, hp, rfl⟩ | rfl
      · obtain ⟨p', hp', hb, hi, hs⟩ := ih p hp
        exact ⟨_, Position.mem_append.mpr (Or.inl ⟨_, Position.mem_append.mpr (Or.inl ⟨p', hp', rfl⟩), rfl⟩),
          hb, Position.heq_comp_right id (Position.space_eq_of_padAfter hb) hi,
          by simp only [hs, Function.comp_id]⟩
      · exact ⟨_, Position.mem_append.mpr (Or.inl ⟨_, Position.mem_append.mpr (Or.inr rfl), rfl⟩), rfl,
          HEq.rfl, rfl⟩
    · have step : padAfter depth (StageChain.adjust H off small fixed ok) =
          StageChain.adjust (padAfter depth H) off small fixed ok := if_neg hd
      rw [step]
      exact Position.PaddedFrom.append (E := H.endpoint) ih _ _ _
  | narrow H U W hc pts ih => exact Position.PaddedFrom.append (E := H.endpoint) ih _ _ _
  | subsequence H s hs ih => exact Position.PaddedFrom.append (E := H.endpoint) ih _ _ _

end StageChain

namespace Endpoint

theorem padAfter_short {depth : ℕ} {E : Endpoint source} (h : E.path.length ≤ depth) :
    E.padAfter depth = E :=
  (congrArg (fun H => (⟨E.Tag, E.m, E.k, E.n, E.d, E.F, E.b, E.slots, E.anchors,
    ⟨E.history.oldFree, H⟩⟩ : Endpoint source)) (StageChain.padAfter_short depth E.history.chain h)).trans rfl

theorem padAfter_instructions (depth : ℕ) (E : Endpoint source) :
    (E.padAfter depth).instructions = padInstructions depth E.instructions :=
  StageChain.padAfter_instructions depth E.history.chain

theorem padAfter_path_length (depth : ℕ) (E : Endpoint source) :
    (E.padAfter depth).path.length = (padInstructions depth E.instructions).length := by
  rw [← padAfter_instructions, instructions, List.length_map]

theorem padAfter_paddedFrom (depth : ℕ) (E : Endpoint source) :
    Position.PaddedFrom depth (E.padAfter depth).path E.path :=
  StageChain.padAfter_paddedFrom depth E.history.chain

private theorem inputAt_of_position {D E : Endpoint source} {q : Position source (E.n + E.k)}
    (hq : q ∈ E.path) (hb : q.before = D) (h : D.Earlier E) : HEq (D.inputAt E h) q.input := by
  subst hb
  exact heq_of_eq (inputAt_before hq)

private theorem indexAt_of_position {D E : Endpoint source} {q : Position source (E.n + E.k)}
    (hq : q ∈ E.path) (hb : q.before = D) (h : D.Earlier E) : D.indexAt E h = q.index := by
  subst hb
  exact indexAt_before hq

private theorem inputAt_heq_of_eq {D E : Endpoint source} (e : E = D) (h : D.Earlier E) (g : D.Earlier D) :
    HEq (D.inputAt E h) (D.inputAt D g) := by
  subst e
  rfl

private theorem indexAt_eq_of_eq {D E : Endpoint source} (e : E = D) (h : D.Earlier E) (g : D.Earlier D) :
    D.indexAt E h = D.indexAt D g := by
  subst e
  rfl

/-- A stage with at most `depth` operations is an earlier stage of the padded
endpoint. -/
theorem Earlier.padAfter {depth : ℕ} {D E : Endpoint source} (h : D.Earlier E)
    (short : D.path.length ≤ depth) : D.Earlier (E.padAfter depth) := by
  rcases h with rfl | ⟨q, hq, rfl⟩
  · exact Or.inl (padAfter_short short).symm
  · obtain ⟨q', hq', hb, -, -⟩ := E.padAfter_paddedFrom depth q hq
    exact Or.inr ⟨q', hq', hb.trans (padAfter_short short)⟩

/-- Its input on the padded endpoint is its input on the endpoint. -/
theorem Earlier.padAfter_inputAt {depth : ℕ} {D E : Endpoint source} (h : D.Earlier E)
    (short : D.path.length ≤ depth) :
    D.inputAt (E.padAfter depth) (h.padAfter short) = D.inputAt E h := by
  rcases h with rfl | ⟨q, hq, rfl⟩
  · exact eq_of_heq (inputAt_heq_of_eq (padAfter_short short) _ _)
  · obtain ⟨q', hq', hb, hi, -⟩ := E.padAfter_paddedFrom depth q hq
    rw [padAfter_short short] at hb
    exact eq_of_heq ((inputAt_of_position hq' hb _).trans (hi.trans (inputAt_of_position hq rfl _).symm))

/-- Its clock on the padded endpoint is its clock on the endpoint. -/
theorem Earlier.padAfter_indexAt {depth : ℕ} {D E : Endpoint source} (h : D.Earlier E)
    (short : D.path.length ≤ depth) :
    D.indexAt (E.padAfter depth) (h.padAfter short) = D.indexAt E h := by
  rcases h with rfl | ⟨q, hq, rfl⟩
  · exact indexAt_eq_of_eq (padAfter_short short) _ _
  · obtain ⟨q', hq', hb, -, hs⟩ := E.padAfter_paddedFrom depth q hq
    rw [padAfter_short short] at hb
    exact (indexAt_of_position hq' hb _).trans (hs.trans (indexAt_of_position hq rfl _).symm)

/-- The stage of the padded endpoint after the padded number of operations is
the padded stage. -/
theorem padAfter_atStep (depth : ℕ) (E : Endpoint source) {t : ℕ} (ht : t ≤ E.path.length) :
    (E.padAfter depth).atStep ((E.atStep t).padAfter depth).path.length = (E.atStep t).padAfter depth := by
  rcases ht.lt_or_eq with lt | rfl
  · obtain ⟨q, hq⟩ : ∃ q, E.path[t]? = some q := ⟨_, List.getElem?_eq_getElem lt⟩
    have at_t : E.atStep t = q.before := by
      simp only [atStep, hq, Option.map_some, Option.getD_some]
    obtain ⟨q', hq', hb, -, -⟩ := E.padAfter_paddedFrom depth q (List.mem_of_getElem? hq)
    rw [at_t, ← hb]
    exact (before_earlier hq').atStep_length
  · rw [atStep_length, atStep_length]

end Endpoint

/-- The changes with a selection before each correction. -/
def Change.isAdjust {m k : ℕ} : Change m k → Bool
  | .adjust => true
  | _ => false

theorem Change.eq_adjust_of_isAdjust {m k : ℕ} {c : Change m k} (h : c.isAdjust = true) : c = .adjust := by
  cases c <;> simp_all [Change.isAdjust]

theorem Change.notAdjust_of_isAdjust {m k : ℕ} {c : Change m k} (h : c.isAdjust = false) : c.NotAdjust := by
  cases c <;> simp_all [Change.isAdjust, Change.NotAdjust]

def padChanges {m k : ℕ} (l : List (Change m k)) : List (Change m k) :=
  l.flatMap (fun c => if c.isAdjust then [.select, c] else [c])

theorem flatMap_pad_of_ne (l : List Instruction) (h : ∀ i ∈ l, i ≠ .adjust) :
    l.flatMap (fun i => if i.isAdjust then [.select, i] else [i]) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : a.isAdjust = false := by
      cases e : a.isAdjust
      · rfl
      · exact absurd ((Instruction.isAdjust_iff a).mp e) (h a (List.mem_cons_self ..))
    rw [List.flatMap_cons, ha, ih (fun i hi => h i (List.mem_cons_of_mem a hi)), if_neg Bool.false_ne_true,
      List.singleton_append]

theorem padChanges_instructions {m k : ℕ} (l : List (Change m k)) :
    (padChanges l).flatMap Change.instructions =
      (l.flatMap Change.instructions).flatMap (fun i => if i.isAdjust then [.select, i] else [i]) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [padChanges, List.flatMap_cons, List.flatMap_append] at ih ⊢
    rw [ih]
    congr 1
    cases hc : c.isAdjust
    · rw [if_neg Bool.false_ne_true, List.flatMap_singleton,
        flatMap_pad_of_ne _ (Change.instructions_ne_adjust c (Change.notAdjust_of_isAdjust hc))]
    · obtain rfl := Change.eq_adjust_of_isAdjust hc
      rfl

theorem padInstructions_append (depth : ℕ) (l₁ l₂ : List Instruction) (h : l₁.length = depth) :
    padInstructions depth (l₁ ++ l₂) = l₁ ++ l₂.flatMap (fun i => if i.isAdjust then [.select, i] else [i]) := by
  subst h
  rw [padInstructions, List.take_left, List.drop_left]

namespace Segment

variable {X I E : Endpoint source}

theorem padded_expands (C : Segment X I E) :
    I.instructions ++ (padChanges C.changes).flatMap Change.instructions =
      (E.padAfter I.path.length).instructions := by
  rw [Endpoint.padAfter_instructions, ← C.expands,
    padInstructions_append I.path.length I.instructions (C.changes.flatMap Change.instructions)
      (by rw [Endpoint.instructions, List.length_map]), padChanges_instructions]

/-- The list padded after its start with a selection before each correction,
on the padded endpoint. -/
def padded (C : Segment X I E) : Segment X I (E.padAfter I.path.length) where
  retention := C.retention
  clock := C.clock
  initial := C.initial
  earlier := C.earlier.padAfter le_rfl
  sameFlag := C.sameFlag
  sameFree := C.sameFree
  changes := padChanges C.changes
  expands := C.padded_expands

theorem padded_atStart (C : Segment X I E) : C.padded.atStart = C.atStart :=
  C.earlier.padAfter_inputAt le_rfl

theorem padded_input (C : Segment X I E) : C.padded.input = C.input := by
  funext x
  show C.retention.project (C.padded.atStart x) = C.retention.project (C.atStart x)
  rw [padded_atStart]

theorem padded_index (C : Segment X I E) : C.padded.index = C.index := by
  funext a
  show C.clock (I.indexAt _ (C.earlier.padAfter le_rfl) a) = C.clock (I.indexAt E C.earlier a)
  rw [C.earlier.padAfter_indexAt le_rfl]

end Segment

#print axioms StageChain.padAfter_paddedFrom
#print axioms Endpoint.Earlier.padAfter_inputAt
#print axioms Endpoint.Earlier.padAfter_indexAt
#print axioms Endpoint.padAfter_atStep
#print axioms padChanges_instructions
#print axioms Segment.padded
#print axioms Segment.padded_input
#print axioms Segment.padded_index

end Hilbert16.CleanRoom
