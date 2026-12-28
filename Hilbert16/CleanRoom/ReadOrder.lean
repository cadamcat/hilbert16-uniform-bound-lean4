import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PersistentNames
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WrittenSlot
/-! # A reader comes after the store it reads

At each actual position a formula or a selected equation
index reads only a slot already in the preceding chart. A
store adds one new index. These two facts put corresponding
uses in chronological order.
Source: `05-elimination.tex:48–58,254–269,310–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k d j : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}
  {q p : Position source (E.n + E.k)}

theorem PacketFormula.reads_lt (f : PacketFormula d n m k) (read : f.readsSlot j) : j < d := by
  induction f with
  | base i => exact (show i.val = j from read) ▸ i.isLt
  | ordinary | const | monomial => cases read
  | add f g hf hg | mul f g hf hg => exact Or.elim read hf hg
  | deriv i f hf | freeDeriv i f hf => exact hf read
  | analytic s G O fs ih =>
    obtain ⟨i, hi⟩ := read
    exact ih i hi

theorem Endpoint.each_read (E : Endpoint source) :
    E.EachStep (fun U _ i => ∀ j, i.readsSlot j → j ≤ U.d) := by
  rcases E with ⟨Tag, m, k, n, d, G, c, Y, B, ⟨free, H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f adm ok pos can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    exact ih.append (.absorb f) id s rfl (fun _ _ read => Nat.le_of_lt_succ (f.reads_lt read))
  | move H M _ _ ih =>
    refine ih.append M.instruction (M.input k) id rfl ?_
    intro _ j atj
    cases M <;> cases atj
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    refine ih.append (.solve b u idx) J.input s rfl ?_
    intro _ j atj
    obtain ⟨l, rfl⟩ := atj
    exact Nat.le_of_lt_succ (idx l).isLt
  | adjust H _ _ _ _ ih =>
    exact ih.append .adjust id id rfl (fun _ _ h => by cases h)
  | narrow H U W _ _ ih =>
    exact ih.append (.narrow U W) id id rfl (fun _ _ h => by cases h)
  | subsequence H s _ ih =>
    exact ih.append .select id s rfl (fun _ _ h => by cases h)

theorem Endpoint.read_at_position (hq : q ∈ E.path)
    (read : q.instruction.readsSlot j) : j ≤ q.before.d := by
  have step := E.each_read _ _ (before_instruction hq) j read
  rwa [show q.before.instructions.length = q.before.path.length from List.length_map _,
    (before_earlier hq).atStep_length] at step

theorem Endpoint.feeds_of_slots (hp : p ∈ E.path) (hq : q ∈ E.path)
    (write : p.instruction.writesSlot = some j) (read : q.instruction.readsSlot j) : E.feeds p q := by
  refine ⟨hp, hq, ?_, j, write, read⟩
  have old := Endpoint.read_at_position hq read
  have fresh := (E.write_at_position p hp j write).1
  simp only [instructions, List.length_map]
  by_contra! order
  have le : p.before.path.length ≤ E.path.length := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    rw [E.ordered i p hi]
    exact (List.getElem?_eq_some_iff.mp hi).choose.le
  have earlier := E.atStep_mono order le
  rw [(before_earlier hp).atStep_length, (before_earlier hq).atStep_length] at earlier
  have := earlier.d_le
  omega

#print axioms PacketFormula.reads_lt
#print axioms Endpoint.read_at_position
#print axioms Endpoint.feeds_of_slots

end Hilbert16.CleanRoom
