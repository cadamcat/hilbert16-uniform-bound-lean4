import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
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
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Inputs across the restriction to the zero section

The step that restricts a chart to the zero section of its last ordinary
input inserts a zero there and keeps every other input. So the value of a
slot of the section chart at the common inputs of a point of the
augmented chart is the value of the same slot of the augmented chart at
that point with its transverse input set to zero.
Source: `05-elimination.tex:233–245,264–281`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Move.insert_lower {𝕜 : Type} [Zero 𝕜] {n k : ℕ} (x : Fin (n + k) → 𝕜)
    (i : Fin ((n + 1) + k)) (j : Fin (n + k))
    (h : (i.val < n ∧ j.val = i.val) ∨ (n < i.val ∧ j.val + 1 = i.val)) :
    Move.insert n k x i = x j := by
  rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · obtain ⟨l, rfl⟩ : ∃ l : Fin n, i = Fin.castAdd k (Fin.castSucc l) :=
      ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    simp only [Move.insert, Fin.append_left, Fin.snoc_castSucc]
    congr 1
    exact Fin.ext (by simp [hj])
  · obtain ⟨l, rfl⟩ : ∃ l : Fin k, i = Fin.natAdd (n + 1) l :=
      ⟨⟨i.val - (n + 1), by omega⟩, Fin.ext (by simp; omega)⟩
    simp only [Move.insert, Fin.append_right]
    congr 1
    exact Fin.ext (by simp at hj ⊢; omega)

theorem Move.insert_zero {𝕜 : Type} [Zero 𝕜] {n k : ℕ} (x : Fin (n + k) → 𝕜)
    (i : Fin ((n + 1) + k)) (h : i.val = n) : Move.insert n k x i = 0 := by
  obtain rfl : i = Fin.castAdd k (Fin.last n) := Fin.ext (by simp [h])
  simp only [Move.insert, Fin.append_left, Fin.snoc_last]

variable {Tag₀ : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem Position.append_last {N : ℕ} {E : Endpoint source}
    {ps' : List (Position source (E.n + E.k))} {i : Instruction}
    {f : Space N → Space (E.n + E.k)} {s : ℕ → ℕ} {ps : List (Position source N)}
    {p : Position source N} (h : Position.append E ps' i f s = ps ++ [p]) :
    p = ⟨E, i, f, s⟩ := by
  unfold Position.append at h
  exact (List.singleton_inj.mp (List.append_inj' h rfl).2).symm

/-- If the last instruction of a chain restricts to the zero section,
its last step inserts a zero at that ordinary input. -/
theorem StageChain.restrict_last {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k}
    {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) (a : ℕ) :
    ∀ (ps : List (Position source (n + k))) (p : Position source (n + k)),
      H.path = ps ++ [p] → p.instruction = .restrict a →
      p.before.n = a + 1 ∧ n = a ∧ p.before.k = k ∧
      (∀ x (i : Fin (p.before.n + p.before.k)) (j : Fin (n + k)),
        (i.val < a ∧ j.val = i.val) ∨ (a < i.val ∧ j.val + 1 = i.val) → p.input x i = x j) ∧
      ∀ x (i : Fin (p.before.n + p.before.k)), i.val = a → p.input x i = 0 := by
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
      exact ⟨rfl, rfl, rfl, fun x i j hij => Move.insert_lower x i j hij,
        fun x i hi => Move.insert_zero x i hi⟩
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

/-- Across a final restriction to the zero section, the input at the
earlier chart inserts a zero at the restricted ordinary input. -/
theorem restrict_inputAt {I J : Endpoint source} (h : I.Earlier J) {a : ℕ}
    (instr : J.instructions = I.instructions ++ [.restrict a]) :
    I.n = a + 1 ∧ J.n = a ∧ I.k = J.k ∧
      (∀ x (i : Fin (I.n + I.k)) (j : Fin (J.n + J.k)),
        (i.val < a ∧ j.val = i.val) ∨ (a < i.val ∧ j.val + 1 = i.val) →
          I.inputAt J h x i = x j) ∧
      ∀ x (i : Fin (I.n + I.k)), i.val = a → I.inputAt J h x i = 0 := by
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
    obtain ⟨hn, hJ, hk, lower, zero⟩ := J.history.chain.restrict_last a _ p last hinst
    have input := inputAt_before hp
    refine ⟨hn, hJ, hk, fun x i j hij => ?_, fun x i hi => ?_⟩
    · rw [input]
      exact lower x i j hij
    · rw [input]
      exact zero x i hi

end Endpoint

namespace CommonInputs

variable {U V : Endpoint source} {extra : ℕ} (p : CommonInputs U V extra)

theorem project_apply_lt (x : Space (V.n + V.k)) (j : Fin (U.n + U.k)) (hj : j.val < U.n) :
    p.project x j = x (Fin.castAdd V.k (p.ordinary ⟨j.val, hj⟩)) := by
  obtain ⟨l, rfl⟩ : ∃ l : Fin U.n, j = Fin.castAdd U.k l := ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
  simp only [project, Fin.append_left]
  rfl

theorem project_apply_ge (x : Space (V.n + V.k)) (j : Fin (U.n + U.k)) (hj : U.n ≤ j.val) :
    p.project x j = x ⟨V.n + (j.val - U.n), by have := p.free; omega⟩ := by
  obtain ⟨l, rfl⟩ : ∃ l : Fin U.k, j = Fin.natAdd U.n l :=
    ⟨⟨j.val - U.n, by omega⟩, Fin.ext (by simp; omega)⟩
  simp only [project, Fin.append_right]
  congr 1
  exact Fin.ext (by simp)

end CommonInputs

namespace SectionOf

variable {I J : Endpoint source} (sec : SectionOf I J)

/-- The input at the augmented chart of the common inputs of a point is
that point with its transverse input set to zero. -/
theorem inputAt_project (proj : CommonInputs J I 1) (lower : ∀ i, (proj.ordinary i).val = i.val)
    (w : Fin (I.n + I.k)) (hw : w.val = J.n) (y : Space (I.n + I.k)) :
    I.inputAt J sec.2.2.2.1 (proj.project y) = transverseCenter w y := by
  obtain ⟨-, -, -, insert, zero⟩ := Endpoint.restrict_inputAt sec.2.2.2.1 sec.2.2.2.2
  have hn := sec.1
  have hk := sec.2.1
  funext i
  rcases lt_trichotomy i.val J.n with hlt | heq | hgt
  · have hj : i.val < J.n + J.k := by omega
    rw [insert (proj.project y) i ⟨i.val, hj⟩ (Or.inl ⟨hlt, rfl⟩),
      proj.project_apply_lt y ⟨i.val, hj⟩ hlt, transverseCenter,
      Function.update_of_ne (fun e => by rw [e] at hlt; omega)]
    congr 1
    exact Fin.ext (by simp [lower])
  · rw [zero _ i heq, transverseCenter, show i = w from Fin.ext (heq.trans hw.symm),
      Function.update_self]
  · have hj : i.val - 1 < J.n + J.k := by omega
    rw [insert (proj.project y) i ⟨i.val - 1, hj⟩ (Or.inr ⟨hgt, by simp; omega⟩),
      proj.project_apply_ge y ⟨i.val - 1, hj⟩ (by simp; omega), transverseCenter,
      Function.update_of_ne (fun e => by rw [e] at hgt; omega)]
    congr 1
    exact Fin.ext (by simp; omega)

include sec in
/-- A slot of the section chart at the common inputs of a point is the
same slot of the augmented chart at that point with its transverse input
set to zero. -/
theorem slot_project (proj : CommonInputs J I 1) (lower : ∀ i, (proj.ordinary i).val = i.val)
    (w : Fin (I.n + I.k)) (hw : w.val = J.n) (s : Fin (I.d + 1)) (s' : Fin (J.d + 1))
    (same : s'.val = s.val) (y : Space (I.n + I.k))
    (hy : proj.project y ∈ J.field.core.realDomain) :
    (J.slots s').value (proj.project y) = I.history.value (.base s) (transverseCenter w y) := by
  rw [sec.2.2.2.1.slot s s' same _ hy, sec.inputAt_project proj lower w hw y]
  rfl

end SectionOf

#print axioms Move.insert_lower
#print axioms Move.insert_zero
#print axioms StageChain.restrict_last
#print axioms Endpoint.restrict_inputAt
#print axioms CommonInputs.project_apply_lt
#print axioms CommonInputs.project_apply_ge
#print axioms SectionOf.inputAt_project
#print axioms SectionOf.slot_project

end Hilbert16.CleanRoom
