import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # A history padded with identity selections before its corrections

An identity selection keeps the fields and the regime of a chart: the regime
reindexed along the identity is the regime itself. So a correction may be
preceded by an identity selection without changing the fields, the regime or
any later operation, and a history can be padded with an identity selection
before each correction after a given depth. The padded history has the same
fields and regime at its end and the same operations, with a selection before
each correction after that depth; the history up to that depth is unchanged.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:254–262,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- The corrections among the operations. -/
def Instruction.isAdjust : Instruction → Bool
  | .adjust => true
  | _ => false

theorem Instruction.isAdjust_iff (i : Instruction) : i.isAdjust = true ↔ i = .adjust := by
  cases i <;> simp [Instruction.isAdjust]

/-- The operations with a selection before each correction after the first
`depth` ones. -/
def padInstructions (depth : ℕ) (l : List Instruction) : List Instruction :=
  l.take depth ++ (l.drop depth).flatMap (fun i => if i.isAdjust then [.select, i] else [i])

theorem padInstructions_snoc (depth : ℕ) (l : List Instruction) (i : Instruction) :
    padInstructions depth (l ++ [i]) =
      padInstructions depth l ++ (if depth ≤ l.length ∧ i.isAdjust = true then [.select, i] else [i]) := by
  unfold padInstructions
  by_cases h : depth ≤ l.length
  · rw [List.take_append_of_le_length h, List.drop_append_of_le_length h, List.flatMap_append,
      List.flatMap_singleton, ← List.append_assoc]
    by_cases a : i.isAdjust = true <;> simp [h, a]
  · push_neg at h
    have h' : (l ++ [i]).length ≤ depth := by simp; omega
    rw [List.take_of_length_le h', List.drop_of_length_le h', List.take_of_length_le h.le,
      List.drop_of_length_le h.le]
    simp only [List.flatMap_nil, List.append_nil]
    have : ¬ (depth ≤ l.length ∧ i.isAdjust = true) := fun c => by omega
    rw [if_neg this]

theorem padInstructions_short (depth : ℕ) (l : List Instruction) (h : l.length ≤ depth) :
    padInstructions depth l = l := by
  unfold padInstructions
  rw [List.take_of_length_le h, List.drop_of_length_le h]
  simp

namespace StageChain

variable {Tag₀ : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {m k : ℕ} {F : FlagSignature m k} {free : Fin k₀ ↪o Fin k}

/-- The history with an identity selection before each correction whose
earlier history has at least `depth` operations. -/
def padAfter (depth : ℕ) : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d + 1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    StageChain source free Y B → StageChain source free Y B
  | _, _, _, _, _, _, .start o i => .start o i
  | _, _, _, _, _, _, .absorb H ready f adm ok pos can => .absorb (padAfter depth H) ready f adm ok pos can
  | _, _, _, _, _, _, .move H M ok pts => .move (padAfter depth H) M ok pts
  | _, _, _, _, _, _, .implicit H idx ready reg ok s strict along =>
      .implicit (padAfter depth H) idx ready reg ok s strict along
  | _, _, _, _, _, _, .adjust H off small fixed ok =>
      if depth ≤ H.path.length then
        .adjust (.subsequence (padAfter depth H) id strictMono_id) off small fixed ok
      else .adjust (padAfter depth H) off small fixed ok
  | _, _, _, _, _, _, .narrow H U W h pts => .narrow (padAfter depth H) U W h pts
  | _, _, _, _, _, _, .subsequence H s hs => .subsequence (padAfter depth H) s hs

variable {Tag : Type} {n d : ℕ} {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
  {B : PacketRegimeWitness (Y 0).core}

theorem path_length_append {N : ℕ} (E : Endpoint source) (ps : List (Position source (E.n + E.k)))
    (i : Instruction) (f : Space N → Space (E.n + E.k)) (s : ℕ → ℕ) :
    (Position.append E ps i f s).length = ps.length + 1 := by
  simp [Position.append]

theorem instructions_append {N : ℕ} (E : Endpoint source) (ps : List (Position source (E.n + E.k)))
    (i : Instruction) (f : Space N → Space (E.n + E.k)) (s : ℕ → ℕ) :
    (Position.append E ps i f s).map Position.instruction = ps.map Position.instruction ++ [i] := by
  simp [Position.append, List.map_append, Function.comp_def]

/-- Padding after a depth leaves a history of at most that depth unchanged. -/
theorem padAfter_short (depth : ℕ) (H : StageChain source free Y B) (h : H.path.length ≤ depth) :
    padAfter depth H = H := by
  induction H with
  | start o i => rfl
  | absorb H ready f adm ok pos can ih =>
    have e : (StageChain.absorb H ready f adm ok pos can).path.length = H.path.length + 1 :=
      path_length_append _ _ _ _ _
    show StageChain.absorb (padAfter depth H) ready f adm ok pos can = _
    rw [ih (by omega)]
  | move H M ok pts ih =>
    have e : (StageChain.move H M ok pts).path.length = H.path.length + 1 := path_length_append _ _ _ _ _
    show StageChain.move (padAfter depth H) M ok pts = _
    rw [ih (by omega)]
  | implicit H idx ready reg ok s strict along ih =>
    have e : (StageChain.implicit H idx ready reg ok s strict along).path.length = H.path.length + 1 :=
      path_length_append _ _ _ _ _
    show StageChain.implicit (padAfter depth H) idx ready reg ok s strict along = _
    rw [ih (by omega)]
  | adjust H off small fixed ok ih =>
    have e : (StageChain.adjust H off small fixed ok).path.length = H.path.length + 1 :=
      path_length_append _ _ _ _ _
    have no : ¬ depth ≤ H.path.length := by omega
    have step : padAfter depth (StageChain.adjust H off small fixed ok) =
        StageChain.adjust (padAfter depth H) off small fixed ok := if_neg no
    rw [step, ih (by omega)]
  | narrow H U W hc pts ih =>
    have e : (StageChain.narrow H U W hc pts).path.length = H.path.length + 1 := path_length_append _ _ _ _ _
    show StageChain.narrow (padAfter depth H) U W hc pts = _
    rw [ih (by omega)]
  | subsequence H s hs ih =>
    have e : (StageChain.subsequence H s hs).path.length = H.path.length + 1 := path_length_append _ _ _ _ _
    show StageChain.subsequence (padAfter depth H) s hs = _
    rw [ih (by omega)]

/-- The operations of the padded history. -/
theorem padAfter_instructions (depth : ℕ) (H : StageChain source free Y B) :
    (padAfter depth H).path.map Position.instruction =
      padInstructions depth (H.path.map Position.instruction) := by
  induction H with
  | start o i => exact (padInstructions_short depth [] (Nat.zero_le _)).symm
  | absorb H ready f adm ok pos can ih =>
    have e₁ : (StageChain.absorb (padAfter depth H) ready f adm ok pos can).path.map Position.instruction =
        (padAfter depth H).path.map Position.instruction ++ [.absorb f] := instructions_append _ _ _ _ _
    have e₂ : (StageChain.absorb H ready f adm ok pos can).path.map Position.instruction =
        H.path.map Position.instruction ++ [.absorb f] := instructions_append _ _ _ _ _
    show (StageChain.absorb (padAfter depth H) ready f adm ok pos can).path.map Position.instruction = _
    rw [e₁, e₂, ih, padInstructions_snoc]
    simp [Instruction.isAdjust]
  | move H M ok pts ih =>
    have e₁ : (StageChain.move (padAfter depth H) M ok pts).path.map Position.instruction =
        (padAfter depth H).path.map Position.instruction ++ [M.instruction] := instructions_append _ _ _ _ _
    have e₂ : (StageChain.move H M ok pts).path.map Position.instruction =
        H.path.map Position.instruction ++ [M.instruction] := instructions_append _ _ _ _ _
    show (StageChain.move (padAfter depth H) M ok pts).path.map Position.instruction = _
    rw [e₁, e₂, ih, padInstructions_snoc]
    have : M.instruction.isAdjust = false := by cases M <;> rfl
    simp [this]
  | implicit H idx ready reg ok s strict along ih =>
    have e₁ : (StageChain.implicit (padAfter depth H) idx ready reg ok s strict along).path.map
        Position.instruction = (padAfter depth H).path.map Position.instruction ++ [.solve _ _ idx] :=
      instructions_append _ _ _ _ _
    have e₂ : (StageChain.implicit H idx ready reg ok s strict along).path.map Position.instruction =
        H.path.map Position.instruction ++ [.solve _ _ idx] := instructions_append _ _ _ _ _
    show (StageChain.implicit (padAfter depth H) idx ready reg ok s strict along).path.map
      Position.instruction = _
    rw [e₁, e₂, ih, padInstructions_snoc]
    simp [Instruction.isAdjust]
  | adjust H off small fixed ok ih =>
    have e₂ : (StageChain.adjust H off small fixed ok).path.map Position.instruction =
        H.path.map Position.instruction ++ [.adjust] := instructions_append _ _ _ _ _
    by_cases hd : depth ≤ H.path.length
    · have e₀ : (StageChain.subsequence (padAfter depth H) id strictMono_id).path.map Position.instruction =
          (padAfter depth H).path.map Position.instruction ++ [.select] := instructions_append _ _ _ _ _
      have e₁ : (StageChain.adjust (StageChain.subsequence (padAfter depth H) id strictMono_id)
          off small fixed ok).path.map Position.instruction =
          (StageChain.subsequence (padAfter depth H) id strictMono_id).path.map Position.instruction ++
            [.adjust] := instructions_append _ _ _ _ _
      have step : padAfter depth (StageChain.adjust H off small fixed ok) =
          StageChain.adjust (StageChain.subsequence (padAfter depth H) id strictMono_id) off small fixed ok :=
        if_pos hd
      rw [step]
      refine e₁.trans ?_
      rw [e₀, e₂, ih, padInstructions_snoc, List.length_map, if_pos ⟨hd, rfl⟩, List.append_assoc]
      rfl
    · have e₁ : (StageChain.adjust (padAfter depth H) off small fixed ok).path.map Position.instruction =
          (padAfter depth H).path.map Position.instruction ++ [.adjust] := instructions_append _ _ _ _ _
      have step : padAfter depth (StageChain.adjust H off small fixed ok) =
          StageChain.adjust (padAfter depth H) off small fixed ok := if_neg hd
      rw [step, e₁, e₂, ih, padInstructions_snoc, List.length_map, if_neg (fun c => hd c.1)]
  | narrow H U W hc pts ih =>
    have e₁ : (StageChain.narrow (padAfter depth H) U W hc pts).path.map Position.instruction =
        (padAfter depth H).path.map Position.instruction ++ [.narrow U W] := instructions_append _ _ _ _ _
    have e₂ : (StageChain.narrow H U W hc pts).path.map Position.instruction =
        H.path.map Position.instruction ++ [.narrow U W] := instructions_append _ _ _ _ _
    show (StageChain.narrow (padAfter depth H) U W hc pts).path.map Position.instruction = _
    rw [e₁, e₂, ih, padInstructions_snoc]
    simp [Instruction.isAdjust]
  | subsequence H s hs ih =>
    have e₁ : (StageChain.subsequence (padAfter depth H) s hs).path.map Position.instruction =
        (padAfter depth H).path.map Position.instruction ++ [.select] := instructions_append _ _ _ _ _
    have e₂ : (StageChain.subsequence H s hs).path.map Position.instruction =
        H.path.map Position.instruction ++ [.select] := instructions_append _ _ _ _ _
    show (StageChain.subsequence (padAfter depth H) s hs).path.map Position.instruction = _
    rw [e₁, e₂, ih, padInstructions_snoc]
    simp [Instruction.isAdjust]

end StageChain

#print axioms padInstructions_snoc
#print axioms StageChain.padAfter_short
#print axioms StageChain.padAfter_instructions

end Hilbert16.CleanRoom
