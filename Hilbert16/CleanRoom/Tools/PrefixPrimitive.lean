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
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! Every prefix of a chronological history has the same primitive
start. Source: `05-elimination.tex:35–58,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Position

private theorem first_of_append {D E : Endpoint source} {i : Instruction}
    {f : Space (E.n + E.k) → Space (D.n + D.k)} {s : ℕ → ℕ}
    (path : E.path = Position.append D D.path i f s) : E.first = D.first := by
  unfold Endpoint.first
  rw [path]
  cases D.path <;> rfl

private theorem firstSame_append {D E : Endpoint source} {i : Instruction}
    {f : Space (E.n + E.k) → Space (D.n + D.k)} {s : ℕ → ℕ}
    (path : E.path = Position.append D D.path i f s)
    (old : ∀ p ∈ D.path, p.before.first = D.first) :
    ∀ p ∈ E.path, p.before.first = E.first := by
  have eq := first_of_append path
  intro p hp
  rw [path] at hp
  rcases List.mem_append.mp hp with mem | last
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    exact (old q hq).trans eq.symm
  · obtain rfl := List.mem_singleton.mp last
    exact eq.symm

end Position

variable {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}

/-- The selected primitive does not change along an ordinary history. -/
theorem StageChain.firstSame {free : Fin k ↪o Fin K} (H : StageChain source free Y B) :
    ∀ p ∈ H.endpoint.path, p.before.first = H.endpoint.first := by
  induction H with
  | start O _ => intro p hp; exact False.elim (List.not_mem_nil hp)
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    exact Position.firstSame_append (D := H.endpoint) (i := .absorb f) (f := id)
      (s := fun a => a + (Stage.store_tail Y B f ok r can).choose) rfl ih
  | move H M _ _ ih =>
    exact Position.firstSame_append (D := H.endpoint) (i := M.instruction) (f := M.input K) (s := id) rfl ih
  | @implicit _ _ _ _ c u Y B H idx r reg ok s _ _ ih =>
    exact Position.firstSame_append (D := H.endpoint) (i := .solve c u idx)
      (f := ((Stage.solveWithRaws Y B idx r reg).get ok).input) (s := s) rfl ih
  | adjust H _ _ _ _ ih => exact Position.firstSame_append (D := H.endpoint) (i := .adjust) (f := id) (s := id) rfl ih
  | narrow H U W _ _ ih => exact Position.firstSame_append (D := H.endpoint) (i := .narrow U W) (f := id) (s := id) rfl ih
  | subsequence H s _ ih => exact Position.firstSame_append (D := H.endpoint) (i := .select) (f := id) (s := s) rfl ih

theorem Endpoint.Earlier.first_eq {D E : Endpoint source} (h : D.Earlier E) : D.first = E.first := by
  rcases h with rfl | ⟨p,hp,rfl⟩
  · rfl
  · exact E.history.chain.firstSame p hp

#print axioms Endpoint.Earlier.first_eq

end Hilbert16.CleanRoom
