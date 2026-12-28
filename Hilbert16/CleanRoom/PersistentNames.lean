import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.OpeningSlots
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WrittenSlot
/-! # Persistence of monomial names between instructions

A subsequent instruction cannot overwrite an existing slot.
The table at a later reader therefore gives the same answer
for that slot as immediately after its store.
Source: `05-elimination.tex:48–58,254–269,310–328`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k M : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U E : Endpoint source}

theorem Factors.remember_earlier (known : ℕ → Option (Space M)) (i : Instruction) (j : ℕ)
    (apart : i.writesSlot ≠ some j) : remember known i j = known j := by
  cases i with
  | absorb f =>
    rw [remember]
    split
    · exact Function.update_of_ne (fun eq => apart (congrArg some eq.symm)) _ _
    · rfl
  | _ => rfl

theorem Endpoint.Earlier.named_take (h : U.Earlier E) (M j : ℕ) (old : j ≤ U.d)
    {i : ℕ} (le : U.path.length ≤ i) (hi : i ≤ E.path.length) :
    Factors.named M (E.instructions.take i) j = Factors.named M U.instructions j := by
  induction i, le using Nat.le_induction with
  | base => rw [h.instructions_eq]
  | succ i le ih =>
    have lt : i < E.instructions.length := by simpa [Endpoint.instructions] using hi
    have read := List.getElem?_eq_getElem lt
    have before := h.atStep_after (by simpa [Endpoint.instructions] using le) (by omega : i ≤ E.path.length)
    have apart : E.instructions[i].writesSlot ≠ some j := by
      intro write
      have count := (E.each_write _ _ read j write).1
      exact Nat.not_lt_of_ge (old.trans before.d_le) (by omega)
    rw [List.take_add_one, read, Option.toList_some, Factors.named_append,
      List.foldl_cons, List.foldl_nil, Factors.remember_earlier _ _ _ apart]
    exact ih (by omega)

theorem Endpoint.Earlier.named_at (h : U.Earlier E) (M j : ℕ) (old : j ≤ U.d) :
    Factors.named M E.instructions j = Factors.named M U.instructions j := by
  have le : U.path.length ≤ E.path.length := by
    have count := congrArg List.length h.instructions_eq
    simp only [List.length_take, instructions, List.length_map] at count
    omega
  have eq := h.named_take M j old le le_rfl
  rwa [List.take_of_length_le (by simp [instructions])] at eq

theorem Endpoint.after_instruction (E : Endpoint source) (q : Position source (E.n + E.k))
    (hq : q ∈ E.path) :
    (E.atStep (q.before.path.length + 1)).instructions = q.before.instructions ++ [q.instruction] := by
  have before := Endpoint.before_instruction hq
  rw [show q.before.instructions.length = q.before.path.length from List.length_map _] at before
  have lt : q.before.path.length < E.path.length := by
    simpa [instructions] using (List.getElem?_eq_some_iff.mp before).choose
  rw [E.atStep_instructions lt, List.take_add_one, before, Option.toList_some,
    (Endpoint.before_earlier hq).instructions_eq]

#print axioms Factors.remember_earlier
#print axioms Endpoint.Earlier.named_at
#print axioms Endpoint.after_instruction

end Hilbert16.CleanRoom
