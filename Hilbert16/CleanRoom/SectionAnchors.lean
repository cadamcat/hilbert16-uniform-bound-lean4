import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Anchors across the restriction to the zero section

The step that restricts a chart to the zero section of its last ordinary
input samples the anchors by removing that input. So every other input of
an augmented anchor is the corresponding input of the section anchor.
Source: `05-elimination.tex:233–245,254–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Move.remove_lower {n k : ℕ} (x : Space ((n + 1) + k))
    (i : Fin ((n + 1) + k)) (j : Fin (n + k))
    (h : (i.val < n ∧ j.val = i.val) ∨ (n < i.val ∧ j.val + 1 = i.val)) :
    x i = Move.remove n k x j := by
  rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · obtain ⟨l, rfl⟩ : ∃ l : Fin n, j = Fin.castAdd k l := ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
    simp only [Move.remove, Fin.append_left]
    congr 1
    exact Fin.ext (by simp at hj ⊢; omega)
  · obtain ⟨l, rfl⟩ : ∃ l : Fin k, j = Fin.natAdd n l :=
      ⟨⟨j.val - n, by omega⟩, Fin.ext (by simp; omega)⟩
    simp only [Move.remove, Fin.append_right]
    congr 1
    exact Fin.ext (by simp at hj ⊢; omega)

variable {Tag₀ : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- If the last instruction of a chain restricts to the zero section,
its anchors are the earlier anchors with that input removed. -/
theorem StageChain.restrict_anchors {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k}
    {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) (a : ℕ) :
    ∀ (ps : List (Position source (n + k))) (p : Position source (n + k)),
      H.path = ps ++ [p] → p.instruction = .restrict a →
      ∀ (s : ℕ) (i : Fin (p.before.n + p.before.k)) (j : Fin (n + k)),
        (i.val < a ∧ j.val = i.val) ∨ (a < i.val ∧ j.val + 1 = i.val) →
        p.before.anchors.point (p.index s) i = B.point s j := by
  induction H with
  | start _ _ =>
    intro ps p h
    simp [StageChain.path] at h
  | absorb H r f _ ok _ can _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | move H M ok points _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases M with
    | affine => cases hi
    | passive => cases hi
    | «section» n' =>
      cases hi
      intro s i j hij
      rw [points.choose_spec]
      exact Move.remove_lower _ i j hij
  | implicit H idx r reg ok s _ _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | adjust H _ _ _ _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | narrow H U W _ _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | subsequence H s _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi

namespace Endpoint

/-- Across a final restriction to the zero section, every input of the
earlier anchor other than the restricted one is the corresponding input of
the later anchor. -/
theorem restrict_anchors {I J : Endpoint source} (h : I.Earlier J) {a : ℕ}
    (instr : J.instructions = I.instructions ++ [.restrict a]) :
    ∀ (s : ℕ) (i : Fin (I.n + I.k)) (j : Fin (J.n + J.k)),
      (i.val < a ∧ j.val = i.val) ∨ (a < i.val ∧ j.val + 1 = i.val) →
      I.anchors.point (I.indexAt J h s) i = J.anchors.point s j := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · have len := congrArg List.length instr
    simp at len
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    have ord := J.ordered i p hi
    have len := congrArg List.length instr
    simp only [instructions, List.length_map, List.length_append, List.length_singleton] at len
    have hlt : i < J.path.length := by omega
    have hp' : J.path[i] = p := (List.getElem?_eq_some_iff.mp hi).2
    have hd : J.path.drop i = [p] := by
      rw [List.drop_eq_getElem_cons hlt, hp', List.drop_eq_nil_of_le (by omega)]
    have last : J.path = J.path.take i ++ [p] := by
      rw [← hd, List.take_append_drop]
    have hinst : p.instruction = .restrict a := by
      have e : J.instructions[i]? = some p.instruction := by
        simp only [instructions, List.getElem?_map, hi, Option.map_some]
      rw [instr, List.getElem?_append_right (by simp only [instructions, List.length_map]; omega)] at e
      simp only [instructions, List.length_map, ord, Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at e
      exact e.symm
    intro s i' j hij
    rw [indexAt_before hp]
    exact J.history.chain.restrict_anchors a _ p last hinst s i' j hij

end Endpoint

#print axioms Move.remove_lower
#print axioms StageChain.restrict_anchors
#print axioms Endpoint.restrict_anchors

end Hilbert16.CleanRoom
