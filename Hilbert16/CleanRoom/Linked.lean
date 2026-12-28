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
import Hilbert16.CleanRoom.Transport
/-! # Transitive ancestry of actual calculated prefixes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

namespace Position

variable {N : ℕ}

/-- Each prefix already contains every stage at which its input
expressions were obtained. -/
def Linked (ps : List (Position source N)) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ p.before.path, q.before ∈ ps.map Position.before

theorem Linked.append {E : Endpoint source}
    (linked : Linked E.path) (change : Instruction) (f : Space N → Space (E.n + E.k))
    (s : ℕ → ℕ) : Linked (Position.append E E.path change f s) := by
  intro p hp q hq
  have earlier : q.before ∈ E.path.map Position.before := by
    rcases List.mem_append.mp hp with old | last
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp old
      exact linked r hr q hq
    · obtain rfl := List.mem_singleton.mp last
      exact List.mem_map.mpr ⟨q,hq,rfl⟩
  rw [Position.append,List.map_append,List.map_map]
  exact List.mem_append_left _ earlier

end Position

theorem StageChain.linked {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B) :
    Position.Linked H.path := by
  induction H with
  | start _ _ => intro p hp; simp [path] at hp
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    exact Position.Linked.append (E := H.endpoint) ih (.absorb f) id
      (fun a => a + (Stage.store_tail Y B f ok r can).choose)
  | move H M _ _ ih =>
    exact Position.Linked.append (E := H.endpoint) ih M.instruction (M.input k) id
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    exact Position.Linked.append (E := H.endpoint) ih (.solve b u idx)
      ((Stage.solveWithRaws Y B idx r reg).get ok).input s
  | adjust H _ _ _ _ ih => exact Position.Linked.append (E := H.endpoint) ih .adjust id id
  | narrow H U W _ _ ih => exact Position.Linked.append (E := H.endpoint) ih (.narrow U W) id id
  | subsequence H s _ ih => exact Position.Linked.append (E := H.endpoint) ih .select id s

/-- A prefix of a prefix is a prefix of the same history.
Source: `05-elimination.tex:256–262,653–673`. -/
theorem Endpoint.Earlier.trans {D E Z : Endpoint source}
    (h : D.Earlier E) (g : E.Earlier Z) : D.Earlier Z := by
  rcases g with rfl | ⟨p,hp,rfl⟩
  · exact h
  rcases h with rfl | ⟨q,hq,rfl⟩
  · exact Or.inr ⟨p,hp,rfl⟩
  exact Or.inr (List.mem_map.mp (Z.history.chain.linked p hp q hq))

#print axioms Endpoint.Earlier.trans

end Hilbert16.CleanRoom
