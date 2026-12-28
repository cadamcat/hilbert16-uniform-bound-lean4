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
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Transport
/-! # Single history steps and one-change segments -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace StageHistory

section plain

variable {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- Pass to a subsequence of the anchors. -/
def subsequence (s : ℕ → ℕ) (strict : StrictMono s) : StageHistory source Y (reindex B s strict) :=
  ⟨H.oldFree, .subsequence H.chain s strict⟩

theorem subsequence_instructions (s : ℕ → ℕ) (strict : StrictMono s) :
    (H.subsequence s strict).endpoint.instructions = H.endpoint.instructions ++ [.select] :=
  Position.append_instructions (E := H.endpoint) .select id s

theorem subsequence_earlier (s : ℕ → ℕ) (strict : StrictMono s) :
    H.endpoint.Earlier (H.subsequence s strict).endpoint :=
  (Endpoint.at_last_step (E := (H.subsequence s strict).endpoint) (D := H.endpoint)
    (i := .select) (f := id) (s := s) rfl).choose

/-- Apply a simultaneous move of all slots. -/
def move {l : ℕ} {c : Space l} (M : Move b c) (ok : (M.calculate Y).isSome)
    (points : RegimeAt (M.slots Y ok 0).core (M.sample k B.point)) :
    StageHistory source (M.slots Y ok) points.choose :=
  ⟨H.oldFree, .move H.chain M ok points⟩

theorem move_instructions {l : ℕ} {c : Space l} (M : Move b c) (ok : (M.calculate Y).isSome)
    (points : RegimeAt (M.slots Y ok 0).core (M.sample k B.point)) :
    (H.move M ok points).endpoint.instructions = H.endpoint.instructions ++ [M.instruction] :=
  Position.append_instructions (E := H.endpoint) M.instruction (M.input k) id

theorem move_earlier {l : ℕ} {c : Space l} (M : Move b c) (ok : (M.calculate Y).isSome)
    (points : RegimeAt (M.slots Y ok 0).core (M.sample k B.point)) :
    H.endpoint.Earlier (H.move M ok points).endpoint :=
  (Endpoint.at_last_step (E := (H.move M ok points).endpoint) (D := H.endpoint)
    (i := M.instruction) (f := M.input k) (s := id) rfl).choose

/-- Restrict to a smaller product retaining the anchors. -/
def narrow (U : Set (Space n)) (W : Set (Space k)) (h : Stage.cuttable Y U W)
    (points : ∀ a, B.point a ∈ productSet U W) :
    StageHistory source (Stage.cut Y U W h) (Stage.cutAnchors Y B U W h points) :=
  ⟨H.oldFree, .narrow H.chain U W h points⟩

theorem narrow_instructions (U : Set (Space n)) (W : Set (Space k)) (h : Stage.cuttable Y U W)
    (points : ∀ a, B.point a ∈ productSet U W) :
    (H.narrow U W h points).endpoint.instructions = H.endpoint.instructions ++ [.narrow U W] :=
  Position.append_instructions (E := H.endpoint) (.narrow U W) id id

theorem narrow_earlier (U : Set (Space n)) (W : Set (Space k)) (h : Stage.cuttable Y U W)
    (points : ∀ a, B.point a ∈ productSet U W) :
    H.endpoint.Earlier (H.narrow U W h points).endpoint :=
  (Endpoint.at_last_step (E := (H.narrow U W h points).endpoint) (D := H.endpoint)
    (i := .narrow U W) (f := id) (s := id) rfl).choose

theorem adjust_instructions (offset : ℕ → Space (n + k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd n (H.oldFree i)) = 0)
    (ok : RegimeAt (Y 0).core (fun a => B.point a + offset a)) :
    (H.adjust offset small fixed ok).endpoint.instructions = H.endpoint.instructions ++ [.adjust] :=
  Position.append_instructions (E := H.endpoint) .adjust id id

theorem adjust_earlier (offset : ℕ → Space (n + k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd n (H.oldFree i)) = 0)
    (ok : RegimeAt (Y 0).core (fun a => B.point a + offset a)) :
    H.endpoint.Earlier (H.adjust offset small fixed ok).endpoint :=
  (Endpoint.at_last_step (E := (H.adjust offset small fixed ok).endpoint) (D := H.endpoint)
    (i := .adjust) (f := id) (s := id) rfl).choose

end plain

section solve

variable {q : ℕ} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- Solve a regular square system on its selected branch. -/
def implicit (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) :
    StageHistory source ((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar along.choose :=
  ⟨H.oldFree, .implicit H.chain idx H.ready reg ok s strict along⟩

/-- The chronology of an implicit step of a chain ends with its own position. -/
private theorem chain_implicit_path {free : Fin k₀ ↪o Fin k} (C : StageChain source free Y B)
    (idx : Fin q → Fin (d + 1)) (ready : Stage.Ready Y) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx ready reg).isSome) (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) :
    (StageChain.implicit C idx ready reg ok s strict along).path =
      Position.append C.endpoint C.path (.solve b u idx)
        ((Stage.solveWithRaws Y B idx ready reg).get ok).input s := by
  simp only [StageChain.path]

/-- The chronology of an implicit step ends with its own position. -/
theorem implicit_path (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) :
    (H.implicit idx reg ok s strict along).endpoint.path =
      Position.append H.endpoint H.path (.solve b u idx)
        ((Stage.solveWithRaws Y B idx H.ready reg).get ok).input s :=
  chain_implicit_path H.chain idx H.ready reg ok s strict along

theorem implicit_instructions (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) :
    (H.implicit idx reg ok s strict along).endpoint.instructions =
      H.endpoint.instructions ++ [.solve b u idx] := by
  rw [Endpoint.instructions, implicit_path]
  exact Position.append_instructions (E := H.endpoint) (.solve b u idx)
    ((Stage.solveWithRaws Y B idx H.ready reg).get ok).input s

theorem implicit_earlier (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) :
    H.endpoint.Earlier (H.implicit idx reg ok s strict along).endpoint :=
  (Endpoint.at_last_step (E := (H.implicit idx reg ok s strict along).endpoint) (D := H.endpoint)
    (i := .solve b u idx) (f := ((Stage.solveWithRaws Y B idx H.ready reg).get ok).input)
    (s := s) (H.implicit_path idx reg ok s strict along)).choose

end solve

end StageHistory

namespace Segment

variable {E E' : Endpoint source}

/-- One change of the list, performed by several history steps from `E`
to `E'` whose instructions are exactly those of the change.
Source: `05-elimination.tex:35–58,254–262`. -/
def single (earlier : E.Earlier E') (sameFlag : E.m = E'.m) (sameFree : E.k = E'.k)
    (c : Change E.m E.k) (expands : E.instructions ++ c.instructions = E'.instructions) :
    Segment E E E' where
  retention := Retention.identity E
  clock := id
  initial := Or.inl ⟨rfl, HEq.rfl, rfl⟩
  earlier := earlier
  sameFlag := sameFlag
  sameFree := sameFree
  changes := [c]
  expands := by
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact expands

theorem single_plain (earlier : E.Earlier E') (sameFlag : E.m = E'.m) (sameFree : E.k = E'.k)
    (c : Change E.m E.k) (expands : E.instructions ++ c.instructions = E'.instructions) :
    (single earlier sameFlag sameFree c expands).Plain := ⟨rfl, rfl⟩

theorem single_changes (earlier : E.Earlier E') (sameFlag : E.m = E'.m) (sameFree : E.k = E'.k)
    (c : Change E.m E.k) (expands : E.instructions ++ c.instructions = E'.instructions) :
    (single earlier sameFlag sameFree c expands).changes = [c] := rfl

end Segment

#print axioms StageHistory.subsequence_instructions
#print axioms StageHistory.subsequence_earlier
#print axioms StageHistory.move_instructions
#print axioms StageHistory.move_earlier
#print axioms StageHistory.narrow_instructions
#print axioms StageHistory.narrow_earlier
#print axioms StageHistory.adjust_instructions
#print axioms StageHistory.adjust_earlier
#print axioms StageHistory.implicit_instructions
#print axioms StageHistory.implicit_earlier
#print axioms Segment.single
#print axioms Segment.single_plain

end Hilbert16.CleanRoom
