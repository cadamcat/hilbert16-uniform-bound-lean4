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
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RestrictionThrough
import Hilbert16.CleanRoom.Transport
/-! # The root input and retained node embedding at every prefix -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Position

/-- The actual map to the root and its retained node embedding are
read through every position in the chronological list. -/
def RootReads (E : Endpoint source) : Prop := ∀ p ∈ E.path,
  E.input = p.before.input ∘ p.input ∧ HEq E.oldNode p.before.oldNode

theorem RootReads.append {E V : Endpoint source} (h : RootReads E) (i : Instruction)
    (f : Space (V.n+V.k) → Space (E.n+E.k)) (s : ℕ → ℕ)
    (path : V.path = Position.append E E.path i f s)
    (input : V.input = E.input ∘ f) (node : HEq V.oldNode E.oldNode) : RootReads V := by
  intro q hq
  rw [path] at hq
  rcases List.mem_append.mp hq with old | last
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp old
    obtain ⟨a,b⟩ := h p hp
    refine ⟨?_,node.trans b⟩
    rw [input,a]
    rfl
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨input,node⟩

end Position

variable {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
  {free : Fin k ↪o Fin K}

theorem StageChain.root_reads (H : StageChain source free Y B) : Position.RootReads H.endpoint := by
  induction H with
  | start O h =>
    intro p hp
    change p ∈ [] at hp
    simp at hp
  | @absorb _ _ _ _ Y B H r f _ ok pos can ih =>
    exact ih.append (.absorb f) id (fun a => a+(Stage.store_tail Y B f ok r can).choose) rfl rfl HEq.rfl
  | move H M ok points ih => exact ih.append M.instruction (M.input _) id rfl rfl HEq.rfl
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ along ih =>
    exact ih.append (.solve b u idx) ((Stage.solveWithRaws Y B idx r reg).get ok).input s rfl rfl HEq.rfl
  | adjust H _ _ _ _ ih => exact ih.append .adjust id id rfl rfl HEq.rfl
  | narrow H U W _ _ ih => exact ih.append (.narrow U W) id id rfl rfl HEq.rfl
  | subsequence H s _ ih => exact ih.append .select id s rfl rfl HEq.rfl

namespace Endpoint

variable {U V : Endpoint source}

theorem Earlier.root_node (h : U.Earlier V) : HEq V.oldNode U.oldNode := by
  rcases h with rfl | ⟨p,hp,rfl⟩
  · rfl
  · exact (V.history.chain.root_reads p hp).2

end Endpoint

#print axioms StageChain.root_reads
#print axioms Endpoint.Earlier.root_input
#print axioms Endpoint.Earlier.root_node

end Hilbert16.CleanRoom
