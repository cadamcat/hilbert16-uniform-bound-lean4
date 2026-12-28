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
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Transport
/-! # Consecutive stages of the chronological calculation

A step property is checked on the actual endpoints on either side of
each instruction. Appending a step preserves all the previously checked
pairs, including the pair ending at the former endpoint.
Source: `05-elimination.tex:254–262,319–332,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U V E : Endpoint source}

def EachStep (E : Endpoint source)
    (test : Endpoint source → Endpoint source → Instruction → Prop) : Prop :=
  ∀ j i, E.instructions[j]? = some i → test (E.atStep j) (E.atStep (j + 1)) i

theorem EachStep.append {test : Endpoint source → Endpoint source → Instruction → Prop}
    (old : U.EachStep test) (i : Instruction)
    (f : Space (V.n + V.k) → Space (U.n + U.k)) (s : ℕ → ℕ)
    (path : V.path = Position.append U U.path i f s)
    (last : U.Earlier V → test U V i) : V.EachStep test := by
  intro j ins atj
  have prior := (at_last_step path).choose
  have eq : V.instructions = U.instructions ++ [i] := by
    rw [instructions, path, Position.append_instructions]
  rw [eq] at atj
  by_cases hj : j < U.instructions.length
  · rw [List.getElem?_append_left hj] at atj
    simp only [instructions, List.length_map] at hj
    rw [prior.atStep_lt hj, prior.atStep_le (Nat.succ_le_of_lt hj)]
    exact old j ins atj
  · have le := le_of_not_gt hj
    have lt := (List.getElem?_eq_some_iff.mp atj).choose
    simp only [List.length_append, List.length_singleton] at lt
    obtain rfl : j = U.instructions.length := by omega
    rw [List.getElem?_append_right le, Nat.sub_self] at atj
    obtain rfl := Option.some.inj atj
    have len : V.path.length = U.path.length + 1 := by simp [path, Position.append]
    simp only [instructions, List.length_map]
    rw [prior.atStep_length, ← len, atStep_length]
    exact last prior

theorem EachStep.earlier (E : Endpoint source) :
    E.EachStep (fun U V _ => U.Earlier V) := by
  rcases E with ⟨Tag, m, k, n, d, G, c, Y, B, ⟨free, H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    exact ih.append (.absorb f) id s rfl (fun h => h)
  | move H M _ _ ih =>
    exact ih.append M.instruction (M.input k) id rfl (fun h => h)
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    exact ih.append (.solve b u idx) J.input s rfl (fun h => h)
  | adjust H _ _ _ _ ih =>
    exact ih.append .adjust id id rfl (fun h => h)
  | narrow H U W _ _ ih =>
    exact ih.append (.narrow U W) id id rfl (fun h => h)
  | subsequence H s _ ih =>
    exact ih.append .select id s rfl (fun h => h)

#print axioms EachStep.append
#print axioms EachStep.earlier

end Hilbert16.CleanRoom.Endpoint
